import ProximityPrize.SubmissionLower.P16HingeBundle
import ProximityPrize.SubmissionLower.P16EarlyStep5
set_option Elab.async false
set_option linter.all false

section
set_option autoImplicit false

section UnitShoreGrid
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
  decide (d≤178315 ∧ e*(j+178315-d)+j ≤ m*178315 ∧ Contact.Tight d b u n a w m) &&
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
  | i,[] => decide ((b+u)*178315 < i)
  | i,x::xs => x.tight_passes d b u n i && tight_schedule d b u n (x.high+1) xs

theorem tight_schedule_sound {xs : List Step} (h : tight_schedule d b u n i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178315) : tight_usable d b u n L := by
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
    (hL : limitAt d (altitude d H) m e ≤ t*178315) : False := by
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
    Tight d b u n a w t ∧ limitAt d L m e ≤ t*178315

structure RidgeGrid (d b u n : ℕ) : Prop where
  tall : Below b u (275+b) (120+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178315 →
     ∀ r : ℕ,b ≤ r → r ≤ b+u →
      RidgeSupply d b u n r L ∨ Biv.tight_usable d b u n L

theorem ridge_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : RidgeGrid d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132102) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H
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
  decide ((d≤178315 ∧ e*(l+178315-d)+l≤m*178315) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178323)/178315
    Contact.Tight d b u n a w t ∧ Contact.limitAt d i m e ≤ t*178315)) &&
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
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Biv
theorem box6_23 : Contact.GridCertificate 132102 23 6 65000000000000000 :=
  grid_sound (xs:=[
    ⟨9775,5621,9949,154,3105404,579444893489202⟩,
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
set_option maxHeartbeats 34000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset Biv
def front7 : Trial := ⟨2085,26,7,87,[18, 15, 12, 8, 3]⟩
namespace Passfront7
def home : List (List Window) := [
  [⟨19,40,720,1560,817816207,4,1⟩,⟨41,160,1600,6360,1649137203,1,1⟩],
  [⟨16,83,600,3280,1658257016,4,1⟩,⟨84,160,3320,6360,4146066714,1,1⟩],
  [⟨13,124,480,4920,2613771408,5,1⟩,⟨125,160,4960,6360,5331553765,1,1⟩],
  [⟨9,100,320,3960,2875942879,4,1⟩,⟨101,160,4000,6360,6525564082,1,1⟩],
  [⟨4,58,297,2280,3042340439,4,1⟩,⟨59,160,2320,6360,7731690935,1,1⟩],
  [⟨3,160,363,6360,5936647913,4,1⟩],
  [⟨3,160,429,6360,6783126220,4,1⟩],
  [⟨4,160,495,6360,7652480080,4,4⟩],
  [⟨4,160,561,6360,8547179625,4,4⟩],
  [⟨4,160,627,6360,9469521526,4,4⟩],
  [⟨5,160,693,6360,10421635472,4,4⟩],
  [⟨5,160,759,6360,11405489235,4,4⟩],
  [⟨5,160,825,6360,12422893795,4,4⟩],
  [⟨6,160,891,6360,13475509064,4,4⟩],
  [⟨6,160,957,6360,26773012511,1,1⟩],
  [⟨6,160,1023,6360,28659379007,1,1⟩],
  [⟨7,160,1089,6360,30590182489,1,1⟩],
  [⟨7,160,1155,6360,32567101032,1,1⟩],
  [⟨7,160,1221,6360,34591704315,1,1⟩],
  [⟨8,160,1287,6360,36665456972,1,1⟩],
  [⟨8,160,1353,6360,38789722186,1,1⟩],
  [⟨8,160,1419,6360,40965765521,1,1⟩],
  [⟨9,160,1485,6360,43194758893,1,1⟩],
  [⟨9,160,1551,6360,45477784659,4,1⟩],
  [⟨9,160,1617,6360,47815839758,4,1⟩],
  [⟨10,160,1683,6360,50209839867,4,1⟩],
  [⟨10,160,1749,6360,52660623534,4,1⟩],
  [⟨10,160,1815,6360,59425732213,4,1⟩],
  [⟨11,160,1881,6360,62148674537,4,1⟩],
  [⟨11,160,1947,6360,64931984234,4,1⟩],
  [⟨11,160,2013,6360,67776294118,4,1⟩],
  [⟨12,160,2079,6360,70682177018,4,1⟩],
  [⟨12,160,2145,6360,73650149117,4,1⟩],
  [⟨12,160,2211,6360,76680673157,4,1⟩],
  [⟨13,160,2277,6360,79774161514,4,1⟩],
  [⟨13,160,2343,6360,82930979128,4,1⟩],
  [⟨13,160,2409,6360,86151446287,4,1⟩],
  [⟨14,160,2475,6360,89435841271,4,1⟩],
  [⟨14,160,2541,6360,92784402859,4,1⟩],
  [⟨14,160,2607,6360,96197332686,4,1⟩],
  [⟨15,160,2673,6360,99674797475,4,1⟩],
  [⟨15,160,2739,6360,103216931131,4,1⟩],
  [⟨15,160,2805,6360,106823836710,4,1⟩],
  [⟨16,160,2871,6360,110495588267,4,1⟩],
  [⟨16,160,2937,6360,114232232587,4,1⟩],
  [⟨16,160,3003,6360,118033790807,4,1⟩],
  [⟨17,160,3069,6360,121900259926,4,1⟩],
  [⟨17,160,3135,6360,125831614228,4,1⟩],
  [⟨17,160,3201,6360,134184492455,4,1⟩],
  [⟨18,160,3267,6360,138352879738,4,1⟩],
  [⟨18,160,3333,6360,142587172623,4,1⟩],
  [⟨18,160,3399,6360,146887276821,4,1⟩],
  [⟨19,160,3465,6360,151253080225,4,1⟩],
  [⟨19,160,3531,6360,155684453875,4,1⟩],
  [⟨19,160,3597,6360,160181252858,5,1⟩],
  [⟨20,160,3663,6360,164743317139,5,1⟩],
  [⟨20,160,3729,6360,169370472344,5,1⟩],
  [⟨20,160,3795,6360,174062530490,5,1⟩],
  [⟨21,160,3861,6360,178819290654,5,1⟩],
  [⟨21,160,3927,6360,183640539610,5,1⟩],
  [⟨21,160,3993,6360,188526052413,5,1⟩],
  [⟨22,160,4059,6360,193475592946,5,1⟩],
  [⟨22,160,4125,6360,198488914427,5,1⟩],
  [⟨22,160,4191,6360,203565759887,5,1⟩],
  [⟨23,160,4257,6360,208705862603,5,1⟩]]
def far : List (List Window) := [
  [⟨1,124,0,0,1,0,0⟩],
  [⟨2,124,0,0,1,0,0⟩],
  [⟨2,124,0,0,1,0,0⟩],
  [⟨2,124,0,0,1,0,0⟩],
  [⟨3,124,0,0,1,0,0⟩],
  [⟨3,124,0,0,1,0,0⟩],
  [⟨3,124,0,0,1,0,0⟩],
  [⟨4,124,0,0,1,0,0⟩],
  [⟨4,124,0,0,1,0,0⟩],
  [⟨4,124,0,0,1,0,0⟩],
  [⟨5,124,0,0,1,0,0⟩],
  [⟨5,124,0,0,1,0,0⟩],
  [⟨5,124,0,0,1,0,0⟩],
  [⟨6,124,0,0,1,0,0⟩],
  [⟨6,124,0,0,1,0,0⟩],
  [⟨6,124,0,0,1,0,0⟩],
  [⟨7,124,0,0,1,0,0⟩],
  [⟨7,124,0,0,1,0,0⟩],
  [⟨7,124,0,0,1,0,0⟩],
  [⟨8,124,0,0,1,0,0⟩],
  [⟨8,124,0,0,1,0,0⟩],
  [⟨8,124,0,0,1,0,0⟩],
  [⟨9,124,0,0,1,0,0⟩],
  [⟨9,124,0,0,1,0,0⟩],
  [⟨9,124,0,0,1,0,0⟩],
  [⟨10,124,0,0,1,0,0⟩],
  [⟨10,124,0,0,1,0,0⟩],
  [⟨10,124,0,0,1,0,0⟩],
  [⟨11,124,0,0,1,0,0⟩],
  [⟨11,124,0,0,1,0,0⟩],
  [⟨11,124,0,0,1,0,0⟩],
  [⟨12,124,0,0,1,0,0⟩],
  [⟨12,124,2145,4920,41353199602,4,1⟩],
  [⟨12,124,2211,4920,42989290093,4,1⟩],
  [⟨13,124,2277,4920,44656062745,4,1⟩],
  [⟨13,124,2343,4920,46353679220,4,1⟩],
  [⟨13,124,2409,4920,48082276916,4,1⟩],
  [⟨14,124,2475,4920,49841970186,4,1⟩],
  [⟨14,124,2541,4920,51632851506,4,1⟩],
  [⟨14,124,2607,4920,53454992580,4,1⟩],
  [⟨15,124,2673,4920,55308445402,4,1⟩],
  [⟨15,124,2739,4920,57193243255,4,1⟩],
  [⟨15,124,2805,4920,59109401662,4,1⟩],
  [⟨16,124,2871,4920,61056919283,1,1⟩],
  [⟨16,124,2937,4920,63035778769,1,1⟩],
  [⟨16,124,3003,4920,65045947556,4,1⟩],
  [⟨17,124,3069,4920,67087378624,1,1⟩],
  [⟨17,124,3135,4920,69160011204,1,1⟩],
  [⟨17,124,3201,4920,71263771449,1,1⟩],
  [⟨18,124,3267,4920,73398573059,1,1⟩],
  [⟨18,124,3333,4920,75564317866,1,1⟩],
  [⟨18,124,3399,4920,77760896392,1,1⟩],
  [⟨19,124,3465,4920,79988188360,1,1⟩],
  [⟨19,124,3531,4920,82246063178,1,1⟩]]
theorem valid : Trimmed front7 160 67 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passfront7
def after7a : Trial := ⟨1130,35,10,87,[5, 3, 0]⟩
namespace Passafter7a
def home : List (List Window) := [
  [⟨6,90,200,3560,908749638,4,1⟩,⟨91,240,3600,9560,2676190737,1,1⟩],
  [⟨4,170,120,6760,1881988342,4,1⟩,⟨171,240,6800,9560,3751065882,1,1⟩],
  [⟨2,214,165,8520,3014907939,4,5⟩,⟨215,240,8560,9560,4839765711,1,1⟩],
  [⟨2,196,231,7800,3555201943,4,5⟩,⟨197,240,7840,9560,5951117208,1,1⟩],
  [⟨3,184,297,7320,4112752422,1,5⟩,⟨185,240,7360,9560,7092203026,1,1⟩],
  [⟨3,175,363,6960,4683547015,1,5⟩,⟨176,240,7000,9560,8269294104,1,1⟩],
  [⟨3,168,429,6680,5271013581,1,5⟩,⟨169,240,6720,9560,9488103307,1,1⟩],
  [⟨4,163,495,6480,5890249258,1,5⟩,⟨164,240,6520,9560,10753868231,1,1⟩],
  [⟨4,159,561,6320,6534651212,1,5⟩,⟨160,240,6360,9560,12071383971,1,1⟩],
  [⟨4,156,627,6200,7213407886,1,5⟩,⟨157,240,6240,9560,13445021910,1,5⟩],
  [⟨5,154,693,6120,7936988276,1,5⟩,⟨155,240,6160,9560,14878746496,1,6⟩],
  [⟨5,153,759,6080,8717273774,1,5⟩,⟨154,237,6120,9440,16249096631,1,6⟩,⟨238,240,9480,9560,16376133884,1,1⟩],
  [⟨5,152,825,6040,9527114110,4,6⟩,⟨153,240,6080,9560,19291844020,1,6⟩],
  [⟨6,152,891,6040,10412427907,4,6⟩,⟨153,237,6080,9440,20854921795,1,7⟩,⟨238,240,9480,9560,21023613575,1,1⟩],
  [⟨6,208,957,8280,24533065721,1,5⟩,⟨209,240,8320,9560,22829081325,1,1⟩],
  [⟨6,208,1023,8280,26502494846,4,6⟩,⟨209,240,8320,9560,24710666474,1,6⟩],
  [⟨7,208,1089,8280,28548621672,4,6⟩,⟨209,240,8320,9560,26670517360,1,6⟩],
  [⟨7,209,1155,8320,30773682269,4,6⟩,⟨210,240,8360,9560,28710534963,1,7⟩],
  [⟨7,210,1221,8360,33097668510,4,7⟩,⟨211,240,8400,9560,30832395652,1,8⟩],
  [⟨8,211,1287,8400,35523680432,4,7⟩,⟨212,240,8440,9560,77101493451,501,6⟩],
  [⟨8,211,1353,8400,37925395144,4,7⟩,⟨212,240,8440,9560,80125791235,501,5⟩],
  [⟨8,212,1419,8440,40553400826,4,8⟩,⟨213,240,8480,9560,83163037027,501,5⟩],
  [⟨9,212,1485,8440,43140034119,4,8⟩,⟨213,240,8480,9560,86213743441,501,1⟩],
  [⟨9,213,1551,8480,45978518946,4,9⟩,⟨214,240,8520,9560,89278347087,501,1⟩],
  [⟨9,214,1617,8520,48931222252,4,9⟩,⟨215,240,8560,9560,92357220481,501,1⟩],
  [⟨10,214,1683,8520,51812390538,4,10⟩,⟨215,240,8560,9560,95450681788,501,1⟩],
  [⟨10,215,1749,8560,54986961720,4,10⟩,⟨216,240,8600,9560,98559002839,501,1⟩],
  [⟨10,224,1815,8920,63951816114,4,10⟩,⟨225,240,8960,9560,57299332676,6,12⟩],
  [⟨11,225,1881,8960,67662796969,4,11⟩,⟨226,240,9000,9560,60446720145,7,13⟩],
  [⟨11,225,1947,8960,71250866365,4,11⟩,⟨226,240,9000,9560,63688096828,7,14⟩],
  [⟨11,226,2013,9000,75214245527,4,12⟩,⟨227,240,9040,9560,111145043039,501,1⟩],
  [⟨12,227,2079,9040,79314256753,4,13⟩,⟨228,240,9080,9560,114330528344,501,1⟩],
  [⟨12,227,2145,9040,83246820470,4,13⟩,⟨228,240,9080,9560,117531837454,501,1⟩],
  [⟨12,228,2211,9080,87608010812,5,14⟩,⟨229,240,9120,9560,120749054861,501,1⟩],
  [⟨13,229,2277,9120,92110788265,5,15⟩,⟨230,240,9160,9560,123982250187,501,1⟩],
  [⟨13,229,2343,9120,96396197674,5,14⟩,⟨230,240,9160,9560,127231479971,501,1⟩],
  [⟨13,230,2409,9160,101168004219,5,16⟩,⟨231,240,9200,9560,130496789229,501,1⟩],
  [⟨14,231,2475,9200,106085952863,5,17⟩,⟨232,240,9240,9560,133778212791,501,1⟩],
  [⟨14,231,2541,9200,110731364947,5,16⟩,⟨232,240,9240,9560,148079305566,501,1⟩],
  [⟨14,232,2607,9240,115925507208,5,18⟩,⟨233,240,9280,9560,151240029792,501,1⟩],
  [⟨15,233,2673,9280,121270050771,5,19⟩,⟨234,240,9320,9560,154405526436,501,1⟩],
  [⟨15,233,2739,9280,126281744307,5,18⟩,⟨234,240,9320,9560,157575922039,501,1⟩],
  [⟨15,234,2805,9320,131909138998,5,19⟩,⟨235,240,9360,9560,114463576507,13,22⟩],
  [⟨16,235,2871,9360,137690974302,5,21⟩,⟨236,240,9400,9560,119035332589,14,21⟩],
  [⟨16,235,2937,9360,143074577997,5,20⟩,⟨236,240,9400,9560,123701943529,14,21⟩],
  [⟨16,236,3003,9400,149145544227,5,21⟩,⟨237,240,9440,9560,128463283512,14,20⟩],
  [⟨17,237,3069,9440,155374825652,6,23⟩,⟨238,240,9480,9560,133319214508,15,19⟩],
  [⟨17,237,3135,9440,161135482629,6,21⟩,⟨238,240,9480,9560,138269587323,15,19⟩],
  [⟨17,240,3201,9560,173735673930,6,16⟩],
  [⟨18,240,3267,9560,179939792591,6,15⟩],
  [⟨18,240,3333,9560,186257132223,6,15⟩],
  [⟨18,240,3399,9560,192687476591,6,14⟩],
  [⟨19,240,3465,9560,199230600081,6,14⟩],
  [⟨19,240,3531,9560,205886268396,6,14⟩],
  [⟨19,240,3597,9560,212654239183,6,13⟩],
  [⟨20,240,3663,9560,219534262593,6,13⟩],
  [⟨20,240,3729,9560,226526081798,6,13⟩],
  [⟨20,240,3795,9560,233629433444,7,12⟩],
  [⟨21,240,3861,9560,240844048070,7,12⟩],
  [⟨21,240,3927,9560,248169650482,7,12⟩],
  [⟨21,240,3993,9560,255605960090,7,12⟩],
  [⟨22,240,4059,9560,263152691223,7,12⟩],
  [⟨22,240,4125,9560,270809553399,7,12⟩],
  [⟨22,240,4191,9560,278576251585,7,11⟩],
  [⟨23,240,4257,9560,286452486420,7,11⟩],
  [⟨23,240,4323,9560,294437954429,8,11⟩],
  [⟨23,240,4389,9560,302532348210,8,11⟩],
  [⟨24,240,4455,9560,310735356603,8,11⟩],
  [⟨24,240,4521,9560,319046664854,8,11⟩],
  [⟨24,240,4587,9560,327465954749,8,11⟩],
  [⟨25,240,4653,9560,335992904749,9,11⟩],
  [⟨25,240,4719,9560,344627190109,9,11⟩],
  [⟨25,240,4785,9560,353368482982,9,11⟩],
  [⟨26,240,4851,9560,362216452518,9,11⟩],
  [⟨26,240,4917,9560,371170764957,10,11⟩],
  [⟨26,240,4983,9560,380231083705,10,11⟩],
  [⟨27,240,5049,9560,389397069415,10,11⟩],
  [⟨27,240,5115,9560,398668380049,10,11⟩],
  [⟨27,240,5181,9560,408044670943,11,11⟩],
  [⟨28,240,5247,9560,421181474230,11,10⟩],
  [⟨28,240,5313,9560,430843975904,11,10⟩],
  [⟨28,240,5379,9560,440611231365,12,10⟩],
  [⟨29,240,5445,9560,450482883518,12,10⟩],
  [⟨29,240,5511,9560,460458572842,13,10⟩],
  [⟨29,240,5577,9560,470537937419,14,10⟩],
  [⟨30,240,5643,9560,480720612972,14,10⟩],
  [⟨30,240,5709,9560,491006232895,15,10⟩],
  [⟨30,240,5775,9560,501394428279,16,10⟩],
  [⟨31,240,5841,9560,511884827938,17,10⟩],
  [⟨31,240,5907,9560,522477058432,19,10⟩],
  [⟨31,240,5973,9560,501880425772,508,6⟩],
  [⟨32,240,6039,9560,510209077609,508,6⟩],
  [⟨32,240,6105,9560,518605809179,509,6⟩],
  [⟨32,240,6171,9560,527070505850,509,6⟩],
  [⟨33,240,6237,9560,535603046429,509,6⟩],
  [⟨33,240,6303,9560,544203303340,509,6⟩],
  [⟨33,240,6369,9560,552871142788,509,6⟩],
  [⟨34,240,6435,9560,561606424928,510,6⟩],
  [⟨34,240,6501,9560,570409004015,510,6⟩],
  [⟨34,240,6567,9560,579278728563,510,6⟩],
  [⟨35,240,6633,9560,588215441482,510,6⟩],
  [⟨35,240,6699,9560,597218980223,511,6⟩],
  [⟨35,240,6765,9560,606289176909,511,6⟩],
  [⟨36,240,6831,9560,615425858468,511,6⟩],
  [⟨36,240,6897,9560,624628846752,512,6⟩],
  [⟨36,240,6963,9560,633897958663,512,6⟩],
  [⟨37,240,7029,9560,643233006260,513,6⟩],
  [⟨37,240,7095,9560,652633796879,513,6⟩]]
def far : List (List Window) := [
  [⟨1,120,0,0,1,0,0⟩],
  [⟨2,120,0,0,1,0,0⟩],
  [⟨2,120,0,0,1,0,0⟩],
  [⟨2,120,0,0,1,0,0⟩],
  [⟨3,120,0,0,1,0,0⟩],
  [⟨3,120,0,0,1,0,0⟩],
  [⟨3,120,0,0,1,0,0⟩],
  [⟨4,120,0,0,1,0,0⟩],
  [⟨4,120,0,0,1,0,0⟩],
  [⟨4,120,0,0,1,0,0⟩],
  [⟨5,120,0,0,1,0,0⟩],
  [⟨5,120,0,0,1,0,0⟩],
  [⟨5,120,0,0,1,0,0⟩],
  [⟨6,120,0,0,1,0,0⟩],
  [⟨6,120,0,0,1,0,0⟩],
  [⟨6,120,0,0,1,0,0⟩],
  [⟨7,120,0,0,1,0,0⟩],
  [⟨7,120,0,0,1,0,0⟩],
  [⟨7,120,0,0,1,0,0⟩],
  [⟨8,120,0,0,1,0,0⟩],
  [⟨8,120,0,0,1,0,0⟩],
  [⟨8,120,0,0,1,0,0⟩],
  [⟨9,120,0,0,1,0,0⟩],
  [⟨9,120,1551,4760,21964152830,1,1⟩],
  [⟨9,120,1617,4760,23145964424,4,1⟩],
  [⟨10,120,1683,4760,24358804844,4,1⟩],
  [⟨10,120,1749,4760,25602982308,4,1⟩],
  [⟨10,120,1815,4760,26878763678,4,1⟩],
  [⟨11,120,1881,4760,28186377306,4,1⟩],
  [⟨11,120,1947,4760,29526015730,4,1⟩],
  [⟨11,120,2013,4760,30897838199,4,1⟩],
  [⟨12,120,2079,4760,32301973041,4,1⟩],
  [⟨12,120,2145,4760,33738519871,4,1⟩],
  [⟨12,120,2211,4760,35207551643,4,1⟩],
  [⟨13,120,2277,4760,36709116555,4,1⟩],
  [⟨13,120,2343,4760,38243239816,4,1⟩],
  [⟨13,120,2409,4760,39809925272,4,1⟩],
  [⟨14,120,2475,4760,41409156912,4,1⟩],
  [⟨14,120,2541,4760,43040900249,4,1⟩],
  [⟨14,120,2607,4760,44705103601,4,1⟩],
  [⟨15,120,2673,4760,46401699254,4,1⟩],
  [⟨15,120,2739,4760,48130604539,4,1⟩],
  [⟨15,120,2805,4760,49891722817,4,1⟩],
  [⟨16,120,2871,4760,51684944384,4,1⟩],
  [⟨16,120,2937,4760,53510147293,4,1⟩],
  [⟨16,120,3003,4760,55367198118,4,1⟩],
  [⟨17,120,3069,4760,57255952638,4,1⟩],
  [⟨17,120,3135,4760,59176256477,4,1⟩],
  [⟨17,120,3201,4760,61127945679,4,1⟩],
  [⟨18,120,3267,4760,63110847240,5,1⟩],
  [⟨18,120,3333,4760,65124779587,5,1⟩],
  [⟨18,120,3399,4760,67169553021,5,1⟩],
  [⟨19,120,3465,4760,69244970119,5,1⟩]]
theorem valid : Trimmed after7a 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passafter7a
def after7b : Trial := ⟨1130,31,11,87,[5, 3, 0]⟩
namespace Passafter7b
def home : List (List Window) := [
  [⟨6,88,200,3480,898489303,4,1⟩,⟨89,244,3520,9720,2698518630,1,1⟩],
  [⟨4,169,120,6720,1876364204,4,1⟩,⟨170,244,6760,9720,3782548619,1,1⟩],
  [⟨2,224,165,8920,3086946725,4,5⟩,⟨225,244,8960,9720,4880803753,1,1⟩],
  [⟨2,205,231,8160,3640199874,4,5⟩,⟨206,244,8200,9720,6002289490,1,1⟩],
  [⟨3,192,297,7640,4207802750,1,5⟩,⟨193,244,7680,9720,7154245157,1,1⟩],
  [⟨3,182,363,7240,4785388370,1,5⟩,⟨183,244,7280,9720,8343082832,1,1⟩],
  [⟨3,175,429,6960,5393133521,1,5⟩,⟨176,244,7000,9720,9574642192,1,1⟩],
  [⟨4,170,495,6760,6034293425,1,5⟩,⟨171,244,6800,9720,10854273608,1,1⟩],
  [⟨4,166,561,6600,6702510179,1,5⟩,⟨167,244,6640,9720,12186871231,1,1⟩],
  [⟨4,163,627,6480,7406998277,1,5⟩,⟨164,244,6520,9720,13576892328,1,1⟩],
  [⟨5,161,693,6400,8158254142,1,5⟩,⟨162,244,6440,9720,15028374874,1,5⟩],
  [⟨5,160,759,6360,8968194779,4,6⟩,⟨161,244,6400,9720,16544957204,1,6⟩],
  [⟨5,159,825,6320,9810043162,4,6⟩,⟨160,244,6360,9720,19492959132,1,6⟩],
  [⟨6,159,891,6320,10729444235,4,6⟩,⟨160,244,6360,9720,21247901799,1,7⟩],
  [⟨6,216,957,8600,25134708601,4,6⟩,⟨217,244,8640,9720,23078154130,1,1⟩],
  [⟨6,216,1023,8600,27166335538,4,6⟩,⟨217,244,8640,9720,24986167684,1,5⟩],
  [⟨7,216,1089,8600,29278522803,4,6⟩,⟨217,244,8640,9720,26974117060,1,6⟩],
  [⟨7,217,1155,8640,31573043752,4,6⟩,⟨218,244,8680,9720,29043924317,1,6⟩],
  [⟨7,218,1221,8680,33970488279,4,7⟩,⟨219,244,8720,9720,31197282546,1,7⟩],
  [⟨8,219,1287,8720,36474001582,4,7⟩,⟨220,244,8760,9720,33435678228,1,8⟩],
  [⟨8,219,1353,8720,38957766968,4,8⟩,⟨220,244,8760,9720,35760412162,1,9⟩],
  [⟨8,220,1419,8760,41671440626,4,8⟩,⟨221,244,8800,9720,38172618820,5,10⟩],
  [⟨9,220,1485,8760,44348304302,4,8⟩,⟨221,244,8800,9720,87338698982,501,1⟩],
  [⟨9,221,1551,8800,47280709521,4,9⟩,⟨222,244,8840,9720,90446523987,501,1⟩],
  [⟨9,222,1617,8840,50331490524,4,10⟩,⟨223,244,8880,9720,93568982338,501,1⟩],
  [⟨10,222,1683,8840,53315275493,4,10⟩,⟨223,244,8880,9720,96706394012,501,1⟩],
  [⟨10,223,1749,8880,56596240614,4,11⟩,⟨224,244,8920,9720,99859032154,501,1⟩],
  [⟨10,233,1815,9280,65980680201,4,11⟩,⟨234,244,9320,9720,58062190333,6,9⟩],
  [⟨11,233,1881,9280,69586208607,4,11⟩,⟨234,244,9320,9720,61260633307,7,9⟩],
  [⟨11,234,1947,9320,73554572903,4,12⟩,⟨235,244,9360,9720,64554899917,7,10⟩],
  [⟨11,235,2013,9360,77662535962,4,13⟩,⟨236,244,9400,9720,67945314528,7,10⟩],
  [⟨12,235,2079,9360,81623538665,5,13⟩,⟨236,244,9400,9720,71432143845,8,10⟩],
  [⟨12,236,2145,9400,85999306112,5,13⟩,⟨237,244,9440,9720,75015603041,8,11⟩],
  [⟨12,237,2211,9440,90519784649,5,15⟩,⟨238,244,9480,9720,78695861207,8,11⟩],
  [⟨13,237,2277,9440,94845091044,5,14⟩,⟨238,244,9480,9720,82473046185,9,11⟩],
  [⟨13,238,2343,9480,99641488749,5,15⟩,⟨239,244,9520,9720,86347248862,9,12⟩],
  [⟨13,239,2409,9520,104587262894,5,16⟩,⟨240,244,9560,9720,90318526978,10,12⟩],
  [⟨14,240,2475,9560,109684071968,5,17⟩,⟨241,244,9600,9720,94386908504,10,12⟩],
  [⟨14,240,2541,9560,114513411774,5,16⟩,⟨241,244,9600,9720,98552394643,10,12⟩],
  [⟨14,241,2607,9600,119896170569,5,18⟩,⟨242,244,9640,9720,102814962487,11,12⟩],
  [⟨15,242,2673,9640,125434212457,5,19⟩,⟨243,244,9680,9720,107174567390,11,12⟩],
  [⟨15,241,2739,9600,130159729184,5,16⟩,⟨242,244,9640,9720,111631145061,11,12⟩],
  [⟨15,238,2805,9480,133938558968,5,12⟩,⟨239,244,9520,9720,116184613436,10,13⟩],
  [⟨16,242,2871,9640,141404173165,5,16⟩,⟨243,244,9680,9720,120834874342,12,12⟩],
  [⟨16,240,2937,9560,145845276400,6,13⟩,⟨241,244,9600,9720,125581814974,11,12⟩],
  [⟨16,239,3003,9520,150880591311,6,12⟩,⟨240,244,9560,9720,130425309217,10,12⟩],
  [⟨17,244,3069,9720,159596342552,6,16⟩],
  [⟨17,244,3135,9720,165534021508,6,16⟩],
  [⟨17,244,3201,9720,176414203991,6,11⟩],
  [⟨18,244,3267,9720,182726193130,6,11⟩],
  [⟨18,244,3333,9720,189153605462,6,11⟩],
  [⟨18,244,3399,9720,195696224914,6,11⟩],
  [⟨19,244,3465,9720,202353826120,6,11⟩],
  [⟨19,244,3531,9720,209126175115,6,11⟩],
  [⟨19,244,3597,9720,216013029958,7,10⟩],
  [⟨20,244,3663,9720,223014141299,7,10⟩],
  [⟨20,244,3729,9720,230129252879,7,10⟩],
  [⟨20,244,3795,9720,237358101995,7,10⟩],
  [⟨21,244,3861,9720,244700419906,7,10⟩],
  [⟨21,244,3927,9720,252155932212,7,10⟩],
  [⟨21,244,3993,9720,259724359190,7,10⟩],
  [⟨22,244,4059,9720,267405416096,7,10⟩],
  [⟨22,244,4125,9720,275198813450,8,10⟩],
  [⟨22,244,4191,9720,283104257278,8,10⟩],
  [⟨23,244,4257,9720,291121449347,8,10⟩],
  [⟨23,244,4323,9720,299250087368,8,10⟩],
  [⟨23,244,4389,9720,307489865185,8,10⟩],
  [⟨24,244,4455,9720,315840472947,8,10⟩],
  [⟨24,244,4521,9720,324301597261,9,9⟩],
  [⟨24,244,4587,9720,332872921334,9,9⟩],
  [⟨25,244,4653,9720,341554125106,9,9⟩],
  [⟨25,244,4719,9720,350344885359,10,9⟩],
  [⟨25,244,4785,9720,359244875833,10,9⟩],
  [⟨26,244,4851,9720,368253767316,10,9⟩],
  [⟨26,244,4917,9720,377371227736,10,9⟩],
  [⟨26,244,4983,9720,386596922245,11,9⟩],
  [⟨27,244,5049,9720,395930513286,11,9⟩],
  [⟨27,244,5115,9720,405371660666,12,9⟩],
  [⟨27,244,5181,9720,414920021615,12,9⟩],
  [⟨28,244,5247,9720,428287127694,12,9⟩],
  [⟨28,244,5313,9720,438127567326,13,9⟩],
  [⟨28,244,5379,9720,448075018000,14,9⟩],
  [⟨29,244,5445,9720,458129124727,14,9⟩],
  [⟨29,244,5511,9720,468289530133,15,9⟩],
  [⟨29,244,5577,9720,478555874501,17,9⟩],
  [⟨30,244,5643,9720,467348697421,508,5⟩],
  [⟨30,244,5709,9720,475468783976,508,5⟩],
  [⟨30,244,5775,9720,483659068052,508,5⟩],
  [⟨31,244,5841,9720,491919472947,508,5⟩],
  [⟨31,244,5907,9720,500249914382,509,6⟩],
  [⟨31,244,5973,9720,508650300717,509,6⟩],
  [⟨32,244,6039,9720,517120533160,509,6⟩],
  [⟨32,244,6105,9720,525660505965,509,6⟩],
  [⟨32,244,6171,9720,534270106627,510,6⟩],
  [⟨33,244,6237,9720,542949216065,510,6⟩],
  [⟨33,244,6303,9720,551697708805,510,6⟩],
  [⟨33,244,6369,9720,560515453147,510,6⟩],
  [⟨34,244,6435,9720,569402311332,511,6⟩],
  [⟨34,244,6501,9720,578358139706,511,6⟩],
  [⟨34,244,6567,9720,587382788866,511,6⟩],
  [⟨35,244,6633,9720,596476103814,512,6⟩],
  [⟨35,244,6699,9720,605637924093,512,6⟩],
  [⟨35,244,6765,9720,614868083929,513,6⟩],
  [⟨36,244,6831,9720,624166412359,513,6⟩],
  [⟨36,244,6897,9720,633532733358,514,6⟩],
  [⟨36,244,6963,9720,642966865962,515,6⟩],
  [⟨37,244,7029,9720,652468624379,515,6⟩]]
def far : List (List Window) := [
  [⟨1,122,0,0,1,0,0⟩],
  [⟨2,122,0,0,1,0,0⟩],
  [⟨2,122,0,0,1,0,0⟩],
  [⟨2,122,0,0,1,0,0⟩],
  [⟨3,122,0,0,1,0,0⟩],
  [⟨3,122,0,0,1,0,0⟩],
  [⟨3,122,0,0,1,0,0⟩],
  [⟨4,122,0,0,1,0,0⟩],
  [⟨4,122,0,0,1,0,0⟩],
  [⟨4,122,0,0,1,0,0⟩],
  [⟨5,122,0,0,1,0,0⟩],
  [⟨5,122,0,0,1,0,0⟩],
  [⟨5,122,0,0,1,0,0⟩],
  [⟨6,122,0,0,1,0,0⟩],
  [⟨6,122,0,0,1,0,0⟩],
  [⟨6,122,0,0,1,0,0⟩],
  [⟨7,122,0,0,1,0,0⟩],
  [⟨7,122,0,0,1,0,0⟩],
  [⟨7,122,0,0,1,0,0⟩],
  [⟨8,122,0,0,1,0,0⟩],
  [⟨8,122,0,0,1,0,0⟩],
  [⟨8,122,0,0,1,0,0⟩],
  [⟨9,122,0,0,1,0,0⟩],
  [⟨9,122,1551,4840,22211426535,1,1⟩],
  [⟨9,122,1617,4840,23410396489,4,1⟩],
  [⟨10,122,1683,4840,24641102905,4,1⟩],
  [⟨10,122,1749,4840,25903859841,4,1⟩],
  [⟨10,122,1815,4840,27198939311,4,1⟩],
  [⟨11,122,1881,4840,28526574217,4,1⟩],
  [⟨11,122,1947,4840,29886961123,4,1⟩],
  [⟨11,122,2013,4840,31280262852,4,1⟩],
  [⟨12,122,2079,4840,32706610915,4,1⟩],
  [⟨12,122,2145,4840,34166107773,4,1⟩],
  [⟨12,122,2211,4840,35658828947,4,1⟩],
  [⟨13,122,2277,4840,37184824959,4,1⟩],
  [⟨13,122,2343,4840,38744123142,4,1⟩],
  [⟨13,122,2409,4840,40336729301,4,1⟩],
  [⟨14,122,2475,4840,41962629248,4,1⟩],
  [⟨14,122,2541,4840,43621790215,4,1⟩],
  [⟨14,122,2607,4840,45314162149,4,1⟩],
  [⟨15,122,2673,4840,47039678902,4,1⟩],
  [⟨15,122,2739,4840,48798259328,4,1⟩],
  [⟨15,122,2805,4840,50589808281,4,1⟩],
  [⟨16,122,2871,4840,52414217530,4,1⟩],
  [⟨16,122,2937,4840,54271366603,4,1⟩],
  [⟨16,122,3003,4840,56161123550,4,1⟩],
  [⟨17,122,3069,4840,58083345648,4,1⟩],
  [⟨17,122,3135,4840,60037880038,5,1⟩],
  [⟨17,122,3201,4840,62024564318,5,1⟩],
  [⟨18,122,3267,4840,64043227070,5,1⟩],
  [⟨18,122,3333,4840,66093688356,5,1⟩],
  [⟨18,122,3399,4840,68175760157,5,1⟩]]
theorem valid : Trimmed after7b 0 0 :=
  speedTrim.sound (M:=home) (N:=far) (by decide +kernel)
end Passafter7b
theorem cross26at7 : Contact.Bridge15 26 7 :=
  ⟨box7_26,twinTest.sound (xs:=[⟨4659906,1485,730,1247,6,162,2,1000000,3174384005,402405768817225655⟩,⟨5884692,1485,730,1245,5,178,2,1000000,3035686253,450365104638502556⟩]) (by decide +kernel),
    _,_,_,Passfront7.valid,Passafter7a.valid,Passafter7b.valid,by decide +kernel⟩
end Pine71.Tests
end
end UnitBridgeStep7
end

section
section
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

section UnitEdgeGrid0
noncomputable section
namespace Pine71.Biv
theorem box15_13 : Contact.GridCertificate 132102 13 15 26975000000000000 :=
  tight_grid_sound (xs:=[
    ⟨823,313,684,6,2126999,16481599571⟩,
    ⟨1102,419,921,8,2331719,54254293091⟩,
    ⟨1102,419,931,8,2536438,55718956959⟩,
    ⟨1075,430,916,8,2638798,56115410499⟩,
    ⟨1009,383,856,7,2741158,39860405192⟩,
    ⟨1159,440,987,8,2843518,70507343556⟩,
    ⟨1145,447,981,8,2945877,71557544722⟩,
    ⟨1145,447,986,8,3048237,72457662862⟩,
    ⟨1145,447,991,8,3150597,73364691047⟩,
    ⟨1131,452,985,8,3252957,73814506971⟩,
    ⟨1131,452,989,8,3304137,74552210718⟩,
    ⟨1131,452,991,8,3329727,74922379736⟩,
    ⟨1105,464,972,8,3355316,75094970220⟩,
    ⟨1105,464,974,8,3406496,75474918082⟩,
    ⟨1105,464,976,8,3457676,75855947380⟩,
    ⟨1105,464,979,8,3508856,76430968102⟩,
    ⟨1105,464,981,8,3560036,76815439680⟩,
    ⟨1105,464,984,8,3611216,77393824288⟩,
    ⟨1080,475,967,8,3662396,77540939935⟩,
    ⟨1080,475,970,8,3713576,78133905213⟩,
    ⟨1080,475,972,8,3764755,78530347214⟩,
    ⟨1080,475,975,8,3815935,79126697042⟩,
    ⟨1080,475,977,8,3841525,79525381713⟩,
    ⟨1080,475,978,8,3867115,79725057816⟩,
    ⟨1055,485,960,8,3892705,79248544236⟩,
    ⟨1055,485,961,8,3918295,79450936838⟩,
    ⟨1055,485,963,8,3969475,79857544499⟩,
    ⟨1055,485,966,8,4020655,80469136352⟩,
    ⟨864,380,779,6,4071835,32898924995⟩,
    ⟨864,380,782,6,4174194,33210232016⟩,
    ⟨844,388,772,6,4378914,33513174781⟩,
    ⟨1003,461,921,7,4583633,68620541617⟩,
    ⟨959,480,902,7,4993072,70562542396⟩]) (by decide +kernel)
theorem box17_7 : Contact.GridCertificate 132102 7 17 29025000000000000 :=
  tight_grid_sound (xs:=[
    ⟨853,324,680,6,1344207,18963375900⟩,
    ⟨888,346,714,6,1763574,23946003014⟩,
    ⟨888,346,730,6,2182941,25301198123⟩,
    ⟨888,346,741,6,2392625,26255545518⟩,
    ⟨860,361,726,6,2602308,26889889663⟩,
    ⟨764,306,647,5,2811992,15694974998⟩,
    ⟨853,324,715,5,3021675,22379259486⟩,
    ⟨853,324,722,5,3231359,22921848949⟩,
    ⟨853,324,728,5,3441042,23392019055⟩,
    ⟨835,334,720,5,3650726,24122535501⟩,
    ⟨835,334,727,5,3860409,24701839876⟩,
    ⟨817,343,720,5,4070093,25384042789⟩,
    ⟨800,352,713,5,4279776,26052657546⟩]) (by decide +kernel)
theorem box9_32 : Contact.GridCertificate 132102 32 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1293,724,1317,14,4613270,241229722896⟩,
    ⟨1168,736,1192,12,4998701,214940348874⟩,
    ⟨1168,736,1202,11,5769562,232849156018⟩,
    ⟨1071,744,1180,10,7311284,241545000041⟩]) (by decide +kernel)
theorem box9_33 : Contact.GridCertificate 132102 33 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1253,702,1293,13,5142372,226026228420⟩,
    ⟨1130,712,1188,11,5924784,210168275033⟩,
    ⟨1036,720,1118,9,7489608,211873072991⟩]) (by decide +kernel)
theorem box10_41 : Contact.GridCertificate 132102 41 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨852,477,867,7,6336321,55333917812⟩,
    ⟨769,484,801,6,7255722,51825984963⟩,
    ⟨704,489,766,5,9094524,53444466717⟩]) (by decide +kernel)
theorem box6_39 : Contact.GridCertificate 132102 39 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1699,1181,1941,19,6588630,1395235365133⟩,
    ⟨1582,1186,1816,15,8024580,1425437448783⟩]) (by decide +kernel)
theorem box6_47 : Contact.GridCertificate 132102 47 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1400,973,1584,13,7830406,727780302838⟩,
    ⟨1302,976,1463,10,9451172,736655711056⟩]) (by decide +kernel)
theorem box6_49 : Contact.GridCertificate 132102 49 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1341,932,1517,12,8140850,630989100437⟩,
    ⟨1247,935,1386,9,9807820,634968588224⟩]) (by decide +kernel)
theorem box8_46 : Contact.GridCertificate 132102 46 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨957,603,1040,8,7853508,128189881615⟩,
    ⟨814,610,911,6,9629496,116058020888⟩]) (by decide +kernel)
theorem box9_47 : Contact.GridCertificate 132102 47 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨778,490,830,6,8097892,57268164931⟩,
    ⟨711,494,797,5,9986144,59672061813⟩]) (by decide +kernel)
theorem box6_50 : Contact.GridCertificate 132102 50 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1148,918,1390,10,9986144,566065506071⟩]) (by decide +kernel)
theorem box3_49 : Contact.GridCertificate 132102 49 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5420,4336,6754,54,9272848,262176965288789⟩]) (by decide +kernel)
theorem box4_50 : Contact.GridCertificate 132102 50 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1615,1292,1976,15,9629496,2108046038116⟩]) (by decide +kernel)
theorem box5_44 : Contact.GridCertificate 132102 44 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1118,838,1341,11,8737876,377482119224⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid0

section UnitEdgeGrid1
noncomputable section
namespace Pine71.Biv
theorem box14_7 : Contact.GridCertificate 132102 7 14 24150000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1330,532,1076,12,1277335,105230598492⟩,
    ⟨1414,551,1154,12,1629831,133267545682⟩,
    ⟨1414,551,1170,12,1806079,137901356826⟩,
    ⟨1359,516,1129,11,1982327,114770547852⟩,
    ⟨1144,435,956,9,2158575,58857913883⟩,
    ⟨1330,532,1126,11,2246699,120414705979⟩,
    ⟨1430,543,1204,11,2334822,147749363437⟩,
    ⟨1414,551,1197,11,2422946,149638770282⟩,
    ⟨1414,551,1203,11,2511070,151495208755⟩,
    ⟨1414,551,1209,11,2599194,153362854916⟩,
    ⟨1414,551,1215,11,2687318,155241607785⟩,
    ⟨1414,551,1221,11,2775442,157131362818⟩,
    ⟨1399,560,1215,11,2863566,160007942533⟩,
    ⟨1399,560,1219,11,2907628,161304850870⟩,
    ⟨1399,560,1222,11,2951690,162280750454⟩,
    ⟨1369,575,1202,11,2995752,163752500229⟩,
    ⟨1369,575,1205,11,3039813,164757734133⟩,
    ⟨1369,575,1209,11,3127937,166102406169⟩,
    ⟨1369,575,1214,11,3171999,167790194895⟩,
    ⟨1369,575,1217,11,3216061,168806542233⟩,
    ⟨1369,575,1219,11,3260123,169487886949⟩,
    ⟨1340,590,1200,11,3304185,171192717578⟩,
    ⟨1340,590,1204,11,3392309,172597927178⟩,
    ⟨1300,546,1160,10,3480433,140787141047⟩,
    ⟨1312,604,1195,11,3568557,177111738528⟩,
    ⟨1273,560,1152,10,3744804,145343924105⟩]) (by decide +kernel)
theorem box17_8 : Contact.GridCertificate 132102 8 17 29225000000000000 :=
  tight_grid_sound (xs:=[
    ⟨881,344,713,6,1907245,23620438826⟩,
    ⟨881,344,732,6,2332388,25212814147⟩,
    ⟨758,303,634,5,2544959,14661159433⟩,
    ⟨758,303,639,5,2651245,14948205504⟩,
    ⟨847,322,704,5,2757530,21288509016⟩,
    ⟨847,322,709,5,2970102,21662731400⟩,
    ⟨847,322,716,5,3182673,22192116534⟩,
    ⟨847,322,723,5,3395244,22727796106⟩,
    ⟨828,331,714,5,3607815,23220144371⟩,
    ⟨828,331,721,5,3820387,23781964754⟩,
    ⟨811,341,714,5,4032958,24580692277⟩,
    ⟨794,349,708,5,4245529,25170583202⟩,
    ⟨853,358,756,5,4458100,31178345944⟩]) (by decide +kernel)
theorem box12_38 : Contact.GridCertificate 132102 38 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨781,390,753,6,5264037,29175230140⟩,
    ⟨781,390,762,6,5507515,30044874909⟩,
    ⟨643,405,638,5,5994470,23246069886⟩,
    ⟨711,398,709,5,6968380,29222508666⟩,
    ⟨592,411,608,4,7942290,24412558126⟩,
    ⟨592,411,635,4,8916200,27112772985⟩]) (by decide +kernel)
theorem box11_39 : Contact.GridCertificate 132102 39 11 (Raw.primary.price 11) :=
  tight_grid_sound (xs:=[
    ⟨861,430,855,7,5623120,43802450130⟩,
    ⟨783,438,776,6,6093560,39360353838⟩,
    ⟨707,445,705,5,7034440,36009780301⟩,
    ⟨648,450,723,5,8916200,38924932951⟩]) (by decide +kernel)
theorem box9_36 : Contact.GridCertificate 132102 36 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1030,649,1062,10,5573385,138467172775⟩,
    ⟨1030,649,1068,9,6390450,150961019370⟩,
    ⟨944,656,1037,8,8024580,155141064304⟩]) (by decide +kernel)
theorem box10_39 : Contact.GridCertificate 132102 39 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨899,503,930,8,6048979,67885161146⟩,
    ⟨743,516,772,6,6945278,54302339280⟩,
    ⟨743,516,833,6,8737876,65370355476⟩]) (by decide +kernel)
theorem box6_45 : Contact.GridCertificate 132102 45 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1465,1018,1650,14,7519962,842146399046⟩,
    ⟨1362,1022,1539,11,9094524,860475247588⟩]) (by decide +kernel)
theorem box8_40 : Contact.GridCertificate 132102 40 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1012,703,1124,10,6922176,186385920370⟩,
    ⟨1012,703,1108,8,8559552,211065022654⟩]) (by decide +kernel)
theorem box7_47 : Contact.GridCertificate 132102 47 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1064,739,1163,9,7919568,241769695779⟩,
    ⟨1064,739,1194,8,9629496,282007121336⟩]) (by decide +kernel)
theorem box8_43 : Contact.GridCertificate 132102 43 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨937,651,1059,9,7387842,146349498914⟩,
    ⟨873,655,986,7,9094524,147976314709⟩]) (by decide +kernel)
theorem box9_45 : Contact.GridCertificate 132102 45 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨744,517,796,6,7787448,58061174271⟩,
    ⟨694,520,775,5,9629496,62253001019⟩]) (by decide +kernel)
theorem box3_54 : Contact.GridCertificate 132102 54 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨4908,3926,6135,45,10164468,192156764132171⟩]) (by decide +kernel)
theorem box4_55 : Contact.GridCertificate 132102 55 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1464,1171,1757,12,10521116,1507996922277⟩]) (by decide +kernel)
theorem box4_45 : Contact.GridCertificate 132102 45 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1800,1440,2178,18,8737876,2955789244098⟩]) (by decide +kernel)
theorem box5_49 : Contact.GridCertificate 132102 49 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1000,750,1205,9,9629496,263714630936⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid1

section UnitEdgeGrid2
noncomputable section
namespace Pine71.Biv
theorem box15_11 : Contact.GridCertificate 132102 11 15 26575000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1162,453,955,9,1851208,66251875014⟩,
    ⟨1162,453,967,9,2050152,68337986661⟩,
    ⟨1162,453,978,9,2249096,70279401703⟩,
    ⟨1117,424,936,8,2448040,57710136930⟩,
    ⟨1117,424,946,8,2646984,59241216260⟩,
    ⟨1091,436,933,8,2746456,60271548107⟩,
    ⟨1091,436,938,8,2845928,61071356632⟩,
    ⟨1091,436,943,8,2945400,61876312097⟩,
    ⟨1091,436,945,8,2970268,62199724944⟩,
    ⟨1176,447,1008,8,2995136,76526306625⟩,
    ⟨1176,447,1009,8,3020004,76712799166⟩,
    ⟨1176,447,1010,8,3044872,76899514460⟩,
    ⟨1162,453,1001,8,3094608,77158280499⟩,
    ⟨1162,453,1003,8,3144344,77537775969⟩,
    ⟨1162,453,1006,8,3194080,78109036720⟩,
    ⟨1162,453,1008,8,3243816,78491003757⟩,
    ⟨1148,459,1001,8,3343288,79124011226⟩,
    ⟨1148,459,1006,8,3442760,80096260918⟩,
    ⟨1122,471,991,8,3542232,81114786577⟩,
    ⟨1122,471,996,8,3641704,82124742683⟩,
    ⟨1122,471,1001,8,3741176,83140583373⟩,
    ⟨1122,471,1006,8,3840648,84162075426⟩,
    ⟨1072,493,972,8,3940120,84445266153⟩,
    ⟨1072,493,977,8,4039592,85512743765⟩,
    ⟨1072,493,985,8,4238536,87238896066⟩,
    ⟨1028,514,961,8,4437480,88940324647⟩,
    ⟨1028,514,971,8,4636424,91205462709⟩]) (by decide +kernel)
theorem box17_10 : Contact.GridCertificate 132102 10 17 29625000000000000 :=
  tight_grid_sound (xs:=[
    ⟨869,339,706,6,1757893,22468049347⟩,
    ⟨764,290,630,5,2194587,13358489263⟩,
    ⟨747,299,623,5,2412934,13704949425⟩,
    ⟨835,317,690,5,2631281,19668951742⟩,
    ⟨835,317,697,5,2849628,20164702085⟩,
    ⟨835,317,704,5,3067974,20666676274⟩,
    ⟨816,326,696,5,3286321,21175201977⟩,
    ⟨816,326,703,5,3504668,21702835436⟩,
    ⟨798,335,696,5,3723015,22294306525⟩,
    ⟨798,335,703,5,3941361,22849134701⟩,
    ⟨859,344,752,5,4159708,28445181935⟩,
    ⟨840,353,744,5,4378055,29140561856⟩,
    ⟨840,353,752,5,4596402,29913773120⟩,
    ⟨805,370,731,5,4814748,30595817149⟩]) (by decide +kernel)
theorem box9_31 : Contact.GridCertificate 132102 31 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1311,708,1306,14,4285547,225068747637⟩,
    ⟨1338,749,1338,14,4475375,269898612650⟩,
    ⟨1338,749,1365,14,4855030,283674018061⟩,
    ⟨1208,761,1256,12,5614340,263328778821⟩,
    ⟨1108,770,1192,10,7132960,267733414035⟩]) (by decide +kernel)
theorem box10_34 : Contact.GridCertificate 132102 34 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨1038,581,1039,10,4911352,106096554667⟩,
    ⟨938,591,957,9,5330624,95613672325⟩,
    ⟨938,591,954,8,6169168,102541279672⟩,
    ⟨861,598,927,7,7846256,106581215549⟩]) (by decide +kernel)
theorem box9_37 : Contact.GridCertificate 132102 37 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1002,631,1055,10,5717056,128179050743⟩,
    ⟨1002,631,1058,9,6545672,138548078504⟩,
    ⟨856,642,938,7,8202904,126219368928⟩]) (by decide +kernel)
theorem box10_38 : Contact.GridCertificate 132102 38 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨924,517,937,8,5905308,73406629597⟩,
    ⟨834,525,872,7,6790056,69067739979⟩,
    ⟨764,531,841,6,8559552,71373866679⟩]) (by decide +kernel)
theorem box6_44 : Contact.GridCertificate 132102 44 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1500,1042,1709,15,7364740,919230141205⟩,
    ⟨1395,1046,1605,12,8916200,939819371097⟩]) (by decide +kernel)
theorem box8_38 : Contact.GridCertificate 132102 38 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1068,742,1185,11,6611732,223820903709⟩,
    ⟨1068,742,1179,9,8202904,254839647391⟩]) (by decide +kernel)
theorem box7_51 : Contact.GridCertificate 132102 51 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨976,678,1087,8,8540456,184083459008⟩,
    ⟨976,678,1107,7,10342792,212661218842⟩]) (by decide +kernel)
theorem box8_42 : Contact.GridCertificate 132102 42 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨961,668,1062,9,7232620,155775122461⟩,
    ⟨895,671,993,7,8916200,159099861664⟩]) (by decide +kernel)
theorem box9_44 : Contact.GridCertificate 132102 44 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨834,525,901,7,7632226,73608219339⟩,
    ⟨711,533,781,5,9451172,67132528967⟩]) (by decide +kernel)
theorem box3_53 : Contact.GridCertificate 132102 53 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5003,4002,6274,47,9986144,204656906729903⟩]) (by decide +kernel)
theorem box4_54 : Contact.GridCertificate 132102 54 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1493,1194,1833,13,10342792,1644226150909⟩]) (by decide +kernel)
theorem box4_44 : Contact.GridCertificate 132102 44 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1843,1474,2241,19,8559552,3202450237007⟩]) (by decide +kernel)
theorem box5_48 : Contact.GridCertificate 132102 48 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1022,766,1207,9,9451172,277304887288⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid2

section UnitEdgeGrid3
noncomputable section
namespace Pine71.Biv
theorem box15_12 : Contact.GridCertificate 132102 12 15 26775000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1154,450,959,9,1989103,66159906552⟩,
    ⟨1109,421,918,8,2190935,54291890112⟩,
    ⟨1109,421,928,8,2392767,55763787077⟩,
    ⟨1109,421,938,8,2594599,57255702642⟩,
    ⟨1083,433,925,8,2695515,58243202148⟩,
    ⟨1083,433,930,8,2796431,59022238619⟩,
    ⟨1167,443,995,8,2897347,72859933061⟩,
    ⟨1167,443,1000,8,2998263,73761920326⟩,
    ⟨1154,450,993,8,3048721,74688667791⟩,
    ⟨1154,450,996,8,3099179,75244196375⟩,
    ⟨1154,450,998,8,3149637,75615662936⟩,
    ⟨1154,450,1001,8,3200094,76174526606⟩,
    ⟨1140,456,994,8,3301010,76783690549⟩,
    ⟨1140,456,997,8,3351468,77354083698⟩,
    ⟨1140,456,1000,8,3401926,77926485285⟩,
    ⟨1113,467,982,8,3452384,77995055056⟩,
    ⟨1113,467,984,8,3502842,78385953332⟩,
    ⟨1113,467,988,8,3603758,79170465424⟩,
    ⟨1113,467,993,8,3704674,80156156327⟩,
    ⟨1088,479,978,8,3805590,81068504491⟩,
    ⟨1088,479,983,8,3906506,82087270580⟩,
    ⟨1064,489,970,8,4007421,82650627006⟩,
    ⟨1064,489,975,8,4108337,83696558255⟩,
    ⟨1064,489,980,8,4209253,84748041448⟩,
    ⟨851,391,778,6,4411085,34701238284⟩,
    ⟨1018,509,963,8,4612917,87596936754⟩,
    ⟨958,536,928,8,4814748,88058375871⟩]) (by decide +kernel)
theorem box17_11 : Contact.GridCertificate 132102 11 17 29825000000000000 :=
  tight_grid_sound (xs:=[
    ⟨862,336,706,6,1895789,22127126755⟩,
    ⟨742,297,616,5,2338258,13166581422⟩,
    ⟨829,315,684,5,2559493,19022489063⟩,
    ⟨829,315,691,5,2780727,19506027349⟩,
    ⟨829,315,698,5,3001962,19995701350⟩,
    ⟨810,324,690,5,3223196,20484809363⟩,
    ⟨810,324,697,5,3444431,20999357736⟩,
    ⟨792,333,690,5,3665665,21570323308⟩,
    ⟨862,336,747,5,3886900,26728655170⟩,
    ⟨853,341,747,5,4108134,27503501403⟩,
    ⟨834,350,739,5,4329369,28176955838⟩,
    ⟨834,350,746,5,4550603,28834036170⟩,
    ⟨798,367,725,5,4771838,29485150858⟩,
    ⟨798,367,732,5,4993072,30185972943⟩]) (by decide +kernel)
theorem box11_36 : Contact.GridCertificate 132102 36 11 (Raw.primary.price 11) :=
  tight_grid_sound (xs:=[
    ⟨936,468,915,8,4982876,57442690851⟩,
    ⟨851,477,829,7,5209433,50684483180⟩,
    ⟨851,477,845,7,5662547,53155902399⟩,
    ⟨770,485,777,6,6568774,49169604532⟩,
    ⟨707,491,719,5,7475001,46857479234⟩,
    ⟨707,491,750,5,8381228,51899383029⟩]) (by decide +kernel)
theorem box11_38 : Contact.GridCertificate 132102 38 11 (Raw.primary.price 11) :=
  tight_grid_sound (xs:=[
    ⟨804,450,809,7,5485224,42078415550⟩,
    ⟨727,458,732,6,5949889,37392972610⟩,
    ⟨727,458,762,6,6879218,41299633147⟩,
    ⟨666,463,730,5,8737876,42484823589⟩]) (by decide +kernel)
theorem box9_38 : Contact.GridCertificate 132102 38 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨973,613,1002,9,5860727,113537401940⟩,
    ⟨891,619,948,8,6700894,109305743400⟩,
    ⟨891,619,969,7,8381228,126710435273⟩]) (by decide +kernel)
theorem box10_37 : Contact.GridCertificate 132102 37 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨857,540,884,8,5761637,69655864216⟩,
    ⟨857,540,880,7,6634834,75194949606⟩,
    ⟨734,550,813,6,8381228,70582922197⟩]) (by decide +kernel)
theorem box7_41 : Contact.GridCertificate 132102 41 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1226,852,1356,12,6988236,393247520796⟩,
    ⟨1226,852,1357,10,8559552,451620243396⟩]) (by decide +kernel)
theorem box8_37 : Contact.GridCertificate 132102 37 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1202,757,1303,12,6456510,278931840778⟩,
    ⟨1024,768,1141,9,8024580,252687271891⟩]) (by decide +kernel)
theorem box7_50 : Contact.GridCertificate 132102 50 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨997,693,1091,8,8385234,194976021174⟩,
    ⟨997,693,1114,7,10164468,227097351514⟩]) (by decide +kernel)
theorem box8_49 : Contact.GridCertificate 132102 49 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨896,564,968,7,8319174,101635297097⟩,
    ⟨760,570,836,5,10164468,92045340445⟩]) (by decide +kernel)
theorem box9_43 : Contact.GridCertificate 132102 43 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨782,543,864,7,7477004,71410798507⟩,
    ⟨782,543,878,6,9272848,82447332789⟩]) (by decide +kernel)
theorem box3_52 : Contact.GridCertificate 132102 52 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5101,4081,6349,48,9807820,216303925957335⟩]) (by decide +kernel)
theorem box4_53 : Contact.GridCertificate 132102 53 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1521,1217,1833,13,10164468,1713644377094⟩]) (by decide +kernel)
theorem box4_43 : Contact.GridCertificate 132102 43 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1886,1509,2302,20,8381228,3463899109418⟩]) (by decide +kernel)
theorem box5_51 : Contact.GridCertificate 132102 51 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨959,719,1135,8,9986144,226153757625⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid3

section UnitEdgeGrid4
noncomputable section
namespace Pine71.Biv
theorem box14_6 : Contact.GridCertificate 132102 6 14 23950000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1426,556,1145,13,1139440,130660541134⟩,
    ⟨1442,548,1164,12,1486160,134909845379⟩,
    ⟨1442,548,1189,12,1832880,142216893449⟩,
    ⟨1426,556,1192,12,2006240,146762642436⟩,
    ⟨1255,477,1052,10,2179600,85708032080⟩,
    ⟨1154,439,971,9,2266280,62197460389⟩,
    ⟨1340,536,1140,11,2352960,125887065271⟩,
    ⟨1340,536,1146,11,2439640,127526787167⟩,
    ⟨1442,548,1225,11,2526320,156849320326⟩,
    ⟨1426,556,1218,11,2613000,158881115809⟩,
    ⟨1426,556,1224,11,2699680,160815938473⟩,
    ⟨1426,556,1230,11,2786360,162762037435⟩,
    ⟨1411,564,1224,11,2873040,165180311652⟩,
    ⟨1411,564,1230,11,2959720,167173383729⟩,
    ⟨1382,580,1212,11,3003060,169974397284⟩,
    ⟨1382,580,1214,11,3046400,170665462998⟩,
    ⟨1382,580,1219,11,3133080,172398716425⟩,
    ⟨1382,580,1225,11,3219760,174489063627⟩,
    ⟨1382,580,1230,11,3306440,176239621150⟩,
    ⟨1353,595,1214,11,3393120,179128675462⟩,
    ⟨1353,595,1219,11,3479800,180939671528⟩,
    ⟨1325,610,1204,11,3566480,184029081745⟩]) (by decide +kernel)
theorem box16_6 : Contact.GridCertificate 132102 6 16 27200000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1034,403,841,8,1575322,42381355425⟩,
    ⟨993,377,810,7,1966623,35290114032⟩,
    ⟨742,282,611,5,2162274,11280709688⟩,
    ⟨1034,403,856,7,2357924,45666896602⟩,
    ⟨1034,403,865,7,2553575,46862413445⟩,
    ⟨1034,403,874,7,2749225,48073267692⟩,
    ⟨1034,403,882,7,2944876,49163035298⟩,
    ⟨1002,421,865,7,3140526,50820858760⟩,
    ⟨1002,421,874,7,3336177,52131212627⟩,
    ⟨1002,421,882,7,3531827,53308808991⟩,
    ⟨981,432,872,7,3629653,54400188768⟩,
    ⟨981,432,876,7,3727478,55013929184⟩,
    ⟨961,442,865,7,3825303,55669928625⟩,
    ⟨961,442,869,7,3923128,56301475436⟩]) (by decide +kernel)
theorem box17_9 : Contact.GridCertificate 132102 9 17 29425000000000000 :=
  tight_grid_sound (xs:=[
    ⟨875,341,719,6,2050916,23750977009⟩,
    ⟨753,301,626,5,2481834,14037187301⟩,
    ⟨840,319,696,5,2697293,20333298229⟩,
    ⟨840,319,703,5,2912752,20840500022⟩,
    ⟨840,319,710,5,3128211,21354248127⟩,
    ⟨822,329,702,5,3343670,22011226446⟩,
    ⟨822,329,709,5,3559129,22555087325⟩,
    ⟨804,338,701,5,3774588,23090045090⟩,
    ⟨804,338,708,5,3990047,23659430801⟩,
    ⟨787,346,702,5,4205506,24228071159⟩,
    ⟨846,355,750,5,4420965,30061913861⟩,
    ⟨846,355,757,5,4636424,30752274520⟩]) (by decide +kernel)
theorem box8_34 : Contact.GridCertificate 132102 34 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1313,827,1369,14,5241462,344047778404⟩,
    ⟨1202,835,1277,12,5990844,328564892675⟩,
    ⟨1202,835,1324,11,7489608,382364297220⟩]) (by decide +kernel)
theorem box10_44 : Contact.GridCertificate 132102 44 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨713,449,751,6,6767334,37474207607⟩,
    ⟨713,449,730,5,7721388,39409713300⟩,
    ⟨608,456,661,4,9629496,36818885477⟩]) (by decide +kernel)
theorem box6_41 : Contact.GridCertificate 132102 41 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1614,1122,1830,17,6899074,1168711866901⟩,
    ⟨1501,1126,1689,13,8381228,1184942755430⟩]) (by decide +kernel)
theorem box7_38 : Contact.GridCertificate 132102 38 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1328,923,1475,14,6522570,517207572678⟩,
    ⟨1236,927,1383,11,8024580,530738626997⟩]) (by decide +kernel)
theorem box7_44 : Contact.GridCertificate 132102 44 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1139,792,1288,11,7453902,314028620095⟩,
    ⟨1060,795,1165,8,9094524,312630146522⟩]) (by decide +kernel)
theorem box8_41 : Contact.GridCertificate 132102 41 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨986,685,1066,9,7077398,166121739383⟩,
    ⟨986,685,1099,8,8737876,194946990105⟩]) (by decide +kernel)
theorem box5_42 : Contact.GridCertificate 132102 42 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1263,878,1419,13,6965134,423255739963⟩,
    ⟨1174,880,1310,10,8381228,428652336398⟩]) (by decide +kernel)
theorem box6_51 : Contact.GridCertificate 132102 51 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1196,897,1426,10,10164468,571571488581⟩]) (by decide +kernel)
theorem box3_55 : Contact.GridCertificate 132102 55 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨4818,3854,5993,43,10342792,180519879161100⟩]) (by decide +kernel)
theorem box4_56 : Contact.GridCertificate 132102 56 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1438,1150,1757,12,10699440,1449933915363⟩]) (by decide +kernel)
theorem box4_47 : Contact.GridCertificate 132102 47 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1721,1377,2111,17,9094524,2592570040881⟩]) (by decide +kernel)
theorem box5_53 : Contact.GridCertificate 132102 53 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨865,692,1028,7,10342792,180353945018⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid4

section UnitEdgeGrid5
noncomputable section
namespace Pine71.Biv
theorem box15_10 : Contact.GridCertificate 132102 10 15 26375000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1170,456,950,9,1713312,66170769976⟩,
    ⟨1170,456,972,9,2105425,70041855634⟩,
    ⟨1170,456,985,9,2301482,72382215802⟩,
    ⟨1125,428,944,8,2497538,59968081785⟩,
    ⟨1125,428,954,8,2693594,61545861766⟩,
    ⟨1099,440,940,8,2791622,62464996669⟩,
    ⟨1099,440,945,8,2889650,63286226085⟩,
    ⟨1099,440,950,8,2987679,64112652072⟩,
    ⟨1099,440,955,8,3085707,64944224408⟩,
    ⟨1074,451,939,8,3134721,65239821095⟩,
    ⟨1074,451,942,8,3183735,65754292078⟩,
    ⟨1074,451,944,8,3232749,66098322878⟩,
    ⟨1006,402,876,7,3281763,46253037273⟩,
    ⟨1170,456,1018,8,3330777,81455267289⟩,
    ⟨1157,463,1010,8,3379791,82268287619⟩,
    ⟨1157,463,1014,8,3477819,83070071737⟩,
    ⟨1157,463,1019,8,3575847,84077426073⟩,
    ⟨1131,475,1004,8,3673875,85173479587⟩,
    ⟨1131,475,1008,8,3771904,86007190723⟩,
    ⟨1131,475,1013,8,3869932,87054456089⟩,
    ⟨1106,487,1001,8,4065988,88725266868⟩,
    ⟨1082,498,993,8,4262044,90826995720⟩,
    ⟨1037,518,968,8,4458100,91998706275⟩]) (by decide +kernel)
theorem box15_5 : Contact.GridCertificate 132102 5 15 25375000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1217,475,976,10,1387070,74264216147⟩,
    ⟨1169,444,951,9,1750305,63296780448⟩,
    ⟨1070,407,884,8,2113540,46495140279⟩,
    ⟨1217,475,1016,9,2295158,84201212858⟩,
    ⟨1217,475,1026,9,2476775,86262621353⟩,
    ⟨1217,475,1036,9,2658393,88348422598⟩,
    ⟨1204,482,1036,9,2840010,90743709968⟩,
    ⟨1179,495,1023,9,2930819,92384419294⟩,
    ⟨1179,495,1028,9,3021628,93500775878⟩,
    ⟨1179,495,1033,9,3112437,94623390867⟩,
    ⟨1179,495,1038,9,3203245,95752085856⟩,
    ⟨1144,458,996,8,3294054,77812426240⟩,
    ⟨1144,458,1001,8,3384863,78772883005⟩,
    ⟨1121,471,989,8,3566480,80693415357⟩]) (by decide +kernel)
theorem box18_8 : Contact.GridCertificate 132102 8 18 30850000000000000 :=
  tight_grid_sound (xs:=[
    ⟨770,300,628,5,1951826,14668129888⟩,
    ⟨677,257,555,4,2399259,8587988891⟩,
    ⟨553,210,456,3,2846692,3908196048⟩,
    ⟨553,210,463,3,3070409,4057346687⟩,
    ⟨740,281,621,4,3294125,13372819740⟩,
    ⟨740,281,627,4,3517842,13692359576⟩,
    ⟨723,289,619,4,3741558,13996649046⟩,
    ⟨723,289,625,4,3965275,14332157667⟩,
    ⟨708,297,618,4,4188991,14693315684⟩,
    ⟨708,297,625,4,4412708,15104987368⟩,
    ⟨745,313,654,4,4636424,18759652886⟩]) (by decide +kernel)
theorem box8_36 : Contact.GridCertificate 132102 36 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1237,779,1307,13,5528804,283088052192⟩,
    ⟨1131,786,1211,11,6301288,267980847402⟩,
    ⟨1131,786,1251,10,7846256,310959504341⟩]) (by decide +kernel)
theorem box11_42 : Contact.GridCertificate 132102 42 11 (Raw.primary.price 11) :=
  tight_grid_sound (xs:=[
    ⟨653,411,655,5,6524573,25151183737⟩,
    ⟨653,411,687,5,7500106,28313253150⟩,
    ⟨599,416,651,4,9451172,29257395362⟩]) (by decide +kernel)
theorem box10_36 : Contact.GridCertificate 132102 36 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨977,547,998,9,5617966,90039457569⟩,
    ⟨883,556,935,8,6479612,85275637612⟩,
    ⟨756,567,823,6,8202904,77941936683⟩]) (by decide +kernel)
theorem box7_39 : Contact.GridCertificate 132102 39 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1292,898,1420,13,6677792,467290610077⟩,
    ⟨1292,898,1431,11,8202904,539768733809⟩]) (by decide +kernel)
theorem box7_45 : Contact.GridCertificate 132102 45 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1112,773,1228,10,7609124,283087926386⟩,
    ⟨1035,776,1158,8,9272848,291257227459⟩]) (by decide +kernel)
theorem box7_48 : Contact.GridCertificate 132102 48 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1041,723,1159,9,8074790,228408212716⟩,
    ⟨968,726,1079,7,9807820,232686008372⟩]) (by decide +kernel)
theorem box8_45 : Contact.GridCertificate 132102 45 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨894,621,995,8,7698286,122640119565⟩,
    ⟨832,624,918,6,9451172,124569019608⟩]) (by decide +kernel)
theorem box9_41 : Contact.GridCertificate 132102 41 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨899,566,971,8,7166560,95513846864⟩,
    ⟨767,575,855,6,8916200,87413512335⟩]) (by decide +kernel)
theorem box3_50 : Contact.GridCertificate 132102 50 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5310,4248,6621,52,9451172,245876664570010⟩]) (by decide +kernel)
theorem box4_51 : Contact.GridCertificate 132102 51 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1583,1266,1906,14,9807820,1944068317693⟩]) (by decide +kernel)
theorem box5_45 : Contact.GridCertificate 132102 45 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1026,821,1241,10,8916200,320832337401⟩]) (by decide +kernel)
theorem box5_47 : Contact.GridCertificate 132102 47 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨980,784,1173,9,9272848,272736088400⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid5

section UnitEdgeGrid6
noncomputable section
namespace Pine71.Biv
theorem box16_13 : Contact.GridCertificate 132102 13 16 28600000000000000 :=
  tight_grid_sound (xs:=[
    ⟨983,383,816,7,2149289,36957066989⟩,
    ⟨983,383,825,7,2365154,37973812498⟩,
    ⟨971,388,820,7,2473087,38273993247⟩,
    ⟨636,242,530,4,2581019,6348722710⟩,
    ⟨636,242,533,4,2688952,6437502438⟩,
    ⟨945,359,794,6,2796884,32027684340⟩,
    ⟨945,359,800,6,3012749,32625813636⟩,
    ⟨945,359,806,6,3120682,33230553437⟩,
    ⟨922,369,792,6,3228614,33528892060⟩,
    ⟨922,369,796,6,3336546,33946843912⟩,
    ⟨922,369,800,6,3444478,34367307544⟩,
    ⟨922,369,804,6,3552411,34790261308⟩,
    ⟨901,378,792,6,3660343,35103091142⟩,
    ⟨901,378,796,6,3768276,35540612834⟩,
    ⟨901,378,799,6,3822242,35870408165⟩,
    ⟨880,387,785,6,3876208,35925706551⟩,
    ⟨880,387,788,6,3984141,36263873133⟩,
    ⟨880,387,791,6,4038107,36603463554⟩,
    ⟨948,398,841,6,4092073,45090697260⟩,
    ⟨948,398,846,6,4307937,45749936881⟩,
    ⟨948,398,854,6,4523802,46816703587⟩,
    ⟨906,417,830,6,4739667,47842119349⟩,
    ⟨867,434,813,6,5171396,49143429948⟩]) (by decide +kernel)
theorem box17_12 : Contact.GridCertificate 132102 12 17 30025000000000000 :=
  tight_grid_sound (xs:=[
    ⟨827,347,685,6,2033684,21672658005⟩,
    ⟨736,294,612,5,2257807,12724079209⟩,
    ⟨824,313,678,5,2481929,18392783137⟩,
    ⟨824,313,685,5,2706052,18865251563⟩,
    ⟨824,313,693,5,2930174,19412683608⟩,
    ⟨804,322,684,5,3154296,19812648006⟩,
    ⟨804,322,691,5,3378418,20315613264⟩,
    ⟨857,334,733,5,3490480,25220793330⟩,
    ⟨857,334,736,5,3602541,25474934829⟩,
    ⟨857,334,742,5,3826663,25986926370⟩,
    ⟨827,347,725,5,4050785,26426583324⟩,
    ⟨827,347,733,5,4274907,27146894741⟩,
    ⟨827,347,740,5,4499030,27786582973⟩,
    ⟨792,364,720,5,4723152,28507760410⟩,
    ⟨792,364,727,5,4947274,29189758038⟩,
    ⟨758,379,708,5,5171396,29560674514⟩]) (by decide +kernel)
theorem box18_6 : Contact.GridCertificate 132102 6 18 30450000000000000 :=
  tight_grid_sound (xs:=[
    ⟨781,305,620,5,1664484,14617280591⟩,
    ⟨781,305,638,5,2100366,15696246376⟩,
    ⟨687,261,564,4,2536248,9188596930⟩,
    ⟨672,269,563,4,2972130,9660967456⟩,
    ⟨658,276,560,4,3190071,9993432276⟩,
    ⟨548,219,464,3,3408012,4413850045⟩,
    ⟨750,285,636,4,3625953,14571695226⟩,
    ⟨750,285,642,4,3843894,14910566282⟩,
    ⟨734,294,634,4,4061835,15352484521⟩,
    ⟨734,294,640,4,4279776,15710499775⟩]) (by decide +kernel)
theorem box11_37 : Contact.GridCertificate 132102 37 11 (Raw.primary.price 11) :=
  tight_grid_sound (xs:=[
    ⟨827,463,815,7,5347329,45551934095⟩,
    ⟨827,463,836,7,5806218,48529300610⟩,
    ⟨748,471,769,6,6723996,44917603134⟩,
    ⟨687,477,739,5,8559552,46851574213⟩]) (by decide +kernel)
theorem box11_40 : Contact.GridCertificate 132102 40 11 (Raw.primary.price 11) :=
  tight_grid_sound (xs:=[
    ⟨761,426,762,6,6237231,35403176784⟩,
    ⟨688,433,698,5,7189662,33045631322⟩,
    ⟨590,442,637,4,9094524,31599938226⟩]) (by decide +kernel)
theorem box6_42 : Contact.GridCertificate 132102 42 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1574,1094,1774,16,7054296,1070186181702⟩,
    ⟨1464,1098,1679,13,8559552,1102038540683⟩]) (by decide +kernel)
theorem box7_40 : Contact.GridCertificate 132102 40 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1259,875,1413,13,6833014,436152496627⟩,
    ⟨1172,879,1311,10,8381228,443275617797⟩]) (by decide +kernel)
theorem box7_46 : Contact.GridCertificate 132102 46 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1088,756,1225,10,7764346,268040718630⟩,
    ⟨1088,756,1202,8,9451172,302096503894⟩]) (by decide +kernel)
theorem box7_49 : Contact.GridCertificate 132102 49 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1017,707,1155,9,8230012,215724546439⟩,
    ⟨947,710,1073,7,9986144,218070164562⟩]) (by decide +kernel)
theorem box8_47 : Contact.GridCertificate 132102 47 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨853,593,927,7,8008730,102027777053⟩,
    ⟨853,593,945,6,9807820,119627489971⟩]) (by decide +kernel)
theorem box9_42 : Contact.GridCertificate 132102 42 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨802,557,866,7,7321782,75887882049⟩,
    ⟨802,557,885,6,9094524,89071025356⟩]) (by decide +kernel)
theorem box3_51 : Contact.GridCertificate 132102 51 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5204,4163,6486,50,9629496,230605033504062⟩]) (by decide +kernel)
theorem box4_52 : Contact.GridCertificate 132102 52 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1551,1241,1905,14,9986144,1859371363271⟩]) (by decide +kernel)
theorem box5_46 : Contact.GridCertificate 132102 46 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1067,800,1274,10,9094524,322378263841⟩]) (by decide +kernel)
theorem box5_50 : Contact.GridCertificate 132102 50 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨919,735,1103,8,9807820,221951236987⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid6

section UnitEdgeGrid7
noncomputable section
namespace Pine71.Biv
theorem box16_12 : Contact.GridCertificate 132102 12 16 28400000000000000 :=
  tight_grid_sound (xs:=[
    ⟨989,386,810,7,2011394,36798220814⟩,
    ⟨989,386,829,7,2437348,38974581205⟩,
    ⟨989,386,836,7,2543837,39792445541⟩,
    ⟨641,244,535,4,2650325,6598366963⟩,
    ⟨641,244,538,4,2756814,6689788208⟩,
    ⟨951,361,800,6,2863302,32974596453⟩,
    ⟨951,361,804,6,2969791,33381700139⟩,
    ⟨951,361,809,6,3076279,33894092675⟩,
    ⟨951,361,813,6,3182768,34306795489⟩,
    ⟨951,361,817,6,3289256,34721957251⟩,
    ⟨929,372,803,6,3395745,35235244927⟩,
    ⟨929,372,807,6,3502233,35668165097⟩,
    ⟨929,372,811,6,3608722,36103614347⟩,
    ⟨908,381,799,6,3715210,36434928475⟩,
    ⟨908,381,803,6,3821699,36883975981⟩,
    ⟨908,381,807,6,3928187,37335553142⟩,
    ⟨887,390,795,6,4034676,37635641132⟩,
    ⟨887,390,799,6,4141164,38100703112⟩,
    ⟨955,401,850,6,4247653,46991675413⟩,
    ⟨955,401,854,6,4354141,47535447369⟩,
    ⟨955,401,861,6,4567118,48493756480⟩,
    ⟨914,420,841,6,4993072,50151586112⟩]) (by decide +kernel)
theorem box15_6 : Contact.GridCertificate 132102 6 15 25575000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1207,471,984,10,1530741,74711056468⟩,
    ⟨1159,440,954,9,1899752,62790880658⟩,
    ⟨1207,471,997,9,2084257,79111948356⟩,
    ⟨1207,471,1007,9,2268762,81089409430⟩,
    ⟨1207,471,1018,9,2453268,83292695992⟩,
    ⟨1207,471,1028,9,2637773,85324305765⟩,
    ⟨1170,491,1006,9,2730026,87287445228⟩,
    ⟨1170,491,1011,9,2822278,88361426205⟩,
    ⟨1170,491,1016,9,2914531,89441572530⟩,
    ⟨1170,491,1021,9,3006783,90527813477⟩,
    ⟨1135,454,980,8,3099036,73509909656⟩,
    ⟨1135,454,985,8,3191289,74434146483⟩,
    ⟨1135,454,990,8,3283542,75365998835⟩,
    ⟨1135,454,994,8,3375794,76115366869⟩,
    ⟨1111,467,982,8,3560299,77972407727⟩,
    ⟨1111,467,991,8,3744804,79733217921⟩]) (by decide +kernel)
theorem box18_7 : Contact.GridCertificate 132102 7 18 30650000000000000 :=
  tight_grid_sound (xs:=[
    ⟨775,302,624,5,1808155,14602654473⟩,
    ⟨682,259,553,4,2249813,8630832541⟩,
    ⟨667,267,552,4,2691470,9074737262⟩,
    ⟨667,267,561,4,2912299,9444542865⟩,
    ⟨556,211,466,3,3133128,4159103394⟩,
    ⟨744,283,625,4,3353957,13771851587⟩,
    ⟨744,283,631,4,3574785,14098355490⟩,
    ⟨728,291,623,4,3795614,14413439740⟩,
    ⟨728,291,629,4,4016443,14756232626⟩,
    ⟨713,299,623,4,4237272,15189113680⟩,
    ⟨713,299,629,4,4458100,15549897145⟩]) (by decide +kernel)
theorem box8_35 : Contact.GridCertificate 132102 35 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1273,802,1357,14,5385133,314937374648⟩,
    ⟨1166,810,1265,12,6146066,300039790907⟩,
    ⟨1087,815,1211,10,7667932,309663565715⟩]) (by decide +kernel)
theorem box11_41 : Contact.GridCertificate 132102 41 11 (Raw.primary.price 11) :=
  tight_grid_sound (xs:=[
    ⟨741,415,757,6,6380902,32910749566⟩,
    ⟨670,422,692,5,7344884,30549679232⟩,
    ⟨574,430,629,4,9272848,28764581008⟩]) (by decide +kernel)
theorem box9_39 : Contact.GridCertificate 132102 39 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨948,597,996,9,6004398,105610882537⟩,
    ⟨948,597,994,8,6856116,113872136031⟩,
    ⟨866,602,959,7,8559552,115914220923⟩]) (by decide +kernel)
theorem box7_37 : Contact.GridCertificate 132102 37 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1366,949,1530,15,6367348,573134237520⟩,
    ⟨1272,954,1445,12,7846256,590626972086⟩]) (by decide +kernel)
theorem box7_43 : Contact.GridCertificate 132102 43 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1167,811,1293,11,7298680,333831199047⟩,
    ⟨1086,814,1231,9,8916200,345169536269⟩]) (by decide +kernel)
theorem box10_45 : Contact.GridCertificate 132102 45 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨636,442,680,5,7876610,31834865280⟩,
    ⟨593,445,656,4,9807820,34164953789⟩]) (by decide +kernel)
theorem box5_41 : Contact.GridCertificate 132102 41 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1295,900,1473,14,6809912,463952950326⟩,
    ⟨1203,902,1371,11,8202904,470340769254⟩]) (by decide +kernel)
theorem box6_52 : Contact.GridCertificate 132102 52 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1101,881,1313,9,10342792,485466968085⟩]) (by decide +kernel)
theorem box3_56 : Contact.GridCertificate 132102 56 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨4729,3783,5916,42,10521116,171041238503121⟩]) (by decide +kernel)
theorem box3_46 : Contact.GridCertificate 132102 46 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5783,4626,7259,62,8737876,323760859556944⟩]) (by decide +kernel)
theorem box4_46 : Contact.GridCertificate 132102 46 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1760,1408,2176,18,8916200,2809104412488⟩]) (by decide +kernel)
theorem box5_52 : Contact.GridCertificate 132102 52 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨940,705,1132,8,10164468,215255699687⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid7

section UnitEdgeGrid8
noncomputable section
namespace Pine71.Biv
theorem box14_5 : Contact.GridCertificate 132102 5 14 23750000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1439,561,1169,13,1342489,139668970322⟩,
    ⟨1453,552,1185,12,1683434,142854717134⟩,
    ⟨1439,561,1190,12,1853906,148518347736⟩,
    ⟨1439,561,1202,12,2024378,152257269685⟩,
    ⟨1381,525,1158,11,2194851,126083867694⟩,
    ⟨1163,442,978,9,2280087,64114050974⟩,
    ⟨1352,541,1149,11,2365323,130590539022⟩,
    ⟨1352,541,1155,11,2450559,132280535726⟩,
    ⟨1352,541,1161,11,2535795,133980959880⟩,
    ⟨1453,552,1239,11,2621031,163527241157⟩,
    ⟨1453,552,1245,11,2706267,165476573201⟩,
    ⟨1439,561,1239,11,2791504,168568574807⟩,
    ⟨1439,561,1245,11,2876740,170577944391⟩,
    ⟨1439,561,1251,11,2961976,172598512319⟩,
    ⟨1423,569,1244,11,3047212,174845345947⟩,
    ⟨1394,585,1227,11,3132448,178166403892⟩,
    ⟨1394,585,1233,11,3217684,180309049140⟩,
    ⟨1394,585,1238,11,3302920,182104764492⟩,
    ⟨1394,585,1244,11,3388156,184278033943⟩]) (by decide +kernel)
theorem box15_7 : Contact.GridCertificate 132102 7 15 25775000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1198,467,965,10,1299626,70159673148⟩,
    ⟨1150,437,937,9,1674412,59342711479⟩,
    ⟨1053,400,871,8,2049198,43457044575⟩,
    ⟨1198,467,999,9,2236591,78269879689⟩,
    ⟨1198,467,1010,9,2423984,80417130511⟩,
    ⟨1184,474,1009,9,2611377,82403909308⟩,
    ⟨1150,437,976,8,2798770,67699744069⟩,
    ⟨1159,487,1007,9,2892467,86141509196⟩,
    ⟨1125,450,968,8,2986163,70104882714⟩,
    ⟨1125,450,973,8,3079860,70999092857⟩,
    ⟨1125,450,977,8,3173556,71718331566⟩,
    ⟨1125,450,982,8,3267253,72622168373⟩,
    ⟨1102,463,968,8,3360949,74003844846⟩,
    ⟨1102,463,973,8,3454646,74944403303⟩,
    ⟨1102,463,978,8,3548342,75893839315⟩,
    ⟨1078,474,966,8,3735735,76991887793⟩,
    ⟨1056,486,958,8,3923128,79129349636⟩]) (by decide +kernel)
theorem box17_6 : Contact.GridCertificate 132102 6 17 28825000000000000 :=
  tight_grid_sound (xs:=[
    ⟨859,326,680,6,1206311,19157136525⟩,
    ⟨895,349,712,6,1619903,24144741541⟩,
    ⟨895,349,728,6,2033495,25517601925⟩,
    ⟨895,349,744,6,2447086,26929252869⟩,
    ⟨867,364,732,6,2653882,27865546184⟩,
    ⟨770,308,652,5,2860678,16189741780⟩,
    ⟨754,317,646,5,3067474,16676022283⟩,
    ⟨859,326,727,5,3274269,23590720197⟩,
    ⟨859,326,734,5,3481065,24151205271⟩,
    ⟨841,336,726,5,3687861,24908810092⟩,
    ⟨841,336,732,5,3894657,25416320963⟩,
    ⟨823,346,724,5,4101452,26180846722⟩]) (by decide +kernel)
theorem box9_34 : Contact.GridCertificate 132102 34 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1215,680,1242,12,5286043,201032464394⟩,
    ⟨1096,690,1135,10,6080006,186975108078⟩,
    ⟨1003,697,1108,9,7667932,192479253197⟩]) (by decide +kernel)
theorem box10_42 : Contact.GridCertificate 132102 42 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨831,465,863,7,6479992,51747483104⟩,
    ⟨749,472,795,6,7410944,48123954906⟩,
    ⟨685,476,758,5,9272848,48982674034⟩]) (by decide +kernel)
theorem box6_40 : Contact.GridCertificate 132102 40 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1656,1151,1886,18,6743852,1277387063886⟩,
    ⟨1540,1155,1753,14,8202904,1298298316662⟩]) (by decide +kernel)
theorem box6_48 : Contact.GridCertificate 132102 48 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1370,952,1523,12,7985628,667845113672⟩,
    ⟨1273,955,1455,10,9629496,691239776850⟩]) (by decide +kernel)
theorem box7_42 : Contact.GridCertificate 132102 42 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1196,831,1351,12,7143458,369061426191⟩,
    ⟨1113,835,1238,9,8737876,371094630573⟩]) (by decide +kernel)
theorem box10_43 : Contact.GridCertificate 132102 43 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨730,460,783,6,7566166,43806500354⟩,
    ⟨669,465,753,5,9451172,45724855547⟩]) (by decide +kernel)
theorem box8_48 : Contact.GridCertificate 132102 48 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨835,580,925,7,8163952,96684668251⟩,
    ⟨835,580,939,6,9986144,111956610745⟩]) (by decide +kernel)
theorem box9_40 : Contact.GridCertificate 132102 40 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨843,586,929,8,7011338,92251090762⟩,
    ⟨787,590,863,6,8737876,94857135950⟩]) (by decide +kernel)
theorem box3_48 : Contact.GridCertificate 132102 48 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5536,4429,6944,57,9094524,281882685644591⟩]) (by decide +kernel)
theorem box4_49 : Contact.GridCertificate 132102 49 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1649,1319,1978,15,9451172,2210923747500⟩]) (by decide +kernel)
theorem box5_43 : Contact.GridCertificate 132102 43 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1075,860,1306,11,8559552,375343447932⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid8

section UnitEdgeGrid9
noncomputable section
namespace Pine71.Biv
theorem box15_9 : Contact.GridCertificate 132102 9 15 26175000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1037,394,842,8,1575417,38911402828⟩,
    ⟨1193,453,980,9,1961754,70666994336⟩,
    ⟨1179,460,982,9,2154923,72977824454⟩,
    ⟨1179,460,993,9,2348091,75016911685⟩,
    ⟨1133,431,952,8,2541260,62036231324⟩,
    ⟨1133,431,961,8,2734428,63489624722⟩,
    ⟨1107,443,948,8,2831013,64614210342⟩,
    ⟨1107,443,953,8,2927597,65457333023⟩,
    ⟨1107,443,957,8,3024181,66135628815⟩,
    ⟨1107,443,962,8,3120765,66988201389⟩,
    ⟨1083,455,948,8,3217350,67944741982⟩,
    ⟨1083,455,953,8,3313934,68828017928⟩,
    ⟨1083,455,958,8,3410518,69716539417⟩,
    ⟨1083,455,961,8,3458810,70252406845⟩,
    ⟨1166,466,1023,8,3507102,85976040834⟩,
    ⟨1166,466,1026,8,3603687,86594968934⟩,
    ⟨1140,479,1011,8,3700271,88098274496⟩,
    ⟨1140,479,1018,8,3893439,89602613668⟩,
    ⟨1140,479,1028,8,4086608,91771283303⟩,
    ⟨1092,502,1000,8,4279776,93935793709⟩]) (by decide +kernel)
theorem box15_8 : Contact.GridCertificate 132102 8 15 25975000000000000 :=
  tight_grid_sound (xs:=[
    ⟨1188,463,965,10,1437521,69164473219⟩,
    ⟨1045,397,856,8,1818083,41078730369⟩,
    ⟨1201,456,998,9,2198645,74803522905⟩,
    ⟨1188,463,1001,9,2388926,77429652477⟩,
    ⟨1141,434,959,8,2579206,63992853032⟩,
    ⟨1141,434,969,8,2769487,65648627631⟩,
    ⟨1141,434,976,8,2864628,66820394246⟩,
    ⟨1117,447,961,8,2959768,67980551296⟩,
    ⟨1117,447,966,8,3054909,68852698910⟩,
    ⟨1117,447,971,8,3150049,69730903116⟩,
    ⟨1117,447,975,8,3245189,70438853620⟩,
    ⟨1092,459,960,8,3340329,71285690453⟩,
    ⟨1092,459,965,8,3435470,72200880247⟩,
    ⟨1092,459,970,8,3530610,73121363678⟩,
    ⟨1068,470,956,8,3625751,73793760146⟩,
    ⟨1068,470,961,8,3720891,74742050941⟩,
    ⟨1149,483,1025,8,3911172,92650353514⟩,
    ⟨1149,483,1035,8,4101452,94878625895⟩]) (by decide +kernel)
theorem box12_39 : Contact.GridCertificate 132102 39 12 (Raw.primary.price 12) :=
  tight_grid_sound (xs:=[
    ⟨661,330,640,5,5399045,15109878642⟩,
    ⟨691,387,665,5,5645410,23434411214⟩,
    ⟨691,387,676,5,6138141,24411517014⟩,
    ⟨691,387,702,5,7123602,26807562100⟩,
    ⟨626,394,635,4,8109063,24914363705⟩,
    ⟨626,394,662,4,9094524,27590923157⟩]) (by decide +kernel)
theorem box10_35 : Contact.GridCertificate 132102 35 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨1109,554,1098,10,5049247,109973277396⟩,
    ⟨1007,564,1014,9,5474295,100095997196⟩,
    ⟨910,573,944,8,6324390,93286566700⟩,
    ⟨835,580,917,7,8024580,96827949440⟩]) (by decide +kernel)
theorem box9_35 : Contact.GridCertificate 132102 35 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨1062,669,1113,11,5429714,156098088634⟩,
    ⟨1062,669,1122,10,6235228,169674303046⟩,
    ⟨908,681,1005,8,7846256,155204707445⟩]) (by decide +kernel)
theorem box10_40 : Contact.GridCertificate 132102 40 10 (Raw.primary.price 10) :=
  tight_grid_sound (xs:=[
    ⟨789,497,820,7,6192650,52610553273⟩,
    ⟨789,497,808,6,7100500,56177586999⟩,
    ⟨675,506,741,5,8916200,52855717887⟩]) (by decide +kernel)
theorem box6_43 : Contact.GridCertificate 132102 43 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1535,1067,1715,15,7209518,976833164208⟩,
    ⟨1428,1071,1614,12,8737876,1005873997793⟩]) (by decide +kernel)
theorem box6_46 : Contact.GridCertificate 132102 46 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1432,995,1645,14,7675184,795180523879⟩,
    ⟨1331,998,1531,11,9272848,804388673488⟩]) (by decide +kernel)
theorem box8_39 : Contact.GridCertificate 132102 39 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1039,722,1129,10,6766954,199707297860⟩,
    ⟨968,726,1070,8,8381228,207218475148⟩]) (by decide +kernel)
theorem box8_44 : Contact.GridCertificate 132102 44 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨915,636,997,8,7543064,129825998543⟩,
    ⟨915,636,1022,7,9272848,151914378063⟩]) (by decide +kernel)
theorem box9_46 : Contact.GridCertificate 132102 46 9 (Raw.primary.price 9) :=
  tight_grid_sound (xs:=[
    ⟨727,505,794,6,7942670,54816260336⟩,
    ⟨727,505,802,5,9807820,63710930118⟩]) (by decide +kernel)
theorem box3_57 : Contact.GridCertificate 132102 57 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨4645,3716,5771,40,10699440,160782864701323⟩]) (by decide +kernel)
theorem box3_47 : Contact.GridCertificate 132102 47 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5656,4525,7074,59,8916200,300949227554156⟩]) (by decide +kernel)
theorem box4_48 : Contact.GridCertificate 132102 48 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1684,1347,2045,16,9272848,2392057546461⟩]) (by decide +kernel)
theorem box5_54 : Contact.GridCertificate 132102 54 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨904,678,1062,7,10521116,186191086034⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitEdgeGrid9
end

section
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

section UnitElevate0
noncomputable section
namespace Pine71.Biv
theorem box13_13 : Contact.GridCertificate 132102 13 13 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6111,2322,5108,55,1808774,44628455475842⟩,
    ⟨6645,2525,5565,59,1899989,62958302760720⟩,
    ⟨6645,2525,5596,59,1991204,63829924881823⟩,
    ⟨6111,2322,5170,54,2082418,46222054980422⟩,
    ⟨6645,2525,5639,58,2173633,65386395707254⟩,
    ⟨6645,2525,5669,58,2264847,66247917125194⟩,
    ⟨6645,2525,5683,57,2356062,67026201012041⟩,
    ⟨6645,2525,5701,57,2401669,67550062324197⟩,
    ⟨6645,2525,5716,57,2447276,67988555905609⟩,
    ⟨6645,2658,5758,59,2492884,75285589969788⟩,
    ⟨6111,2444,5305,54,2538491,54148128094351⟩,
    ⟨4888,1955,4252,43,2584098,22288575969810⟩,
    ⟨6111,2444,5329,54,2606902,54753664462449⟩,
    ⟨6645,2658,5791,58,2629705,76833889711505⟩,
    ⟨6111,2444,5327,53,2652509,55082650303215⟩,
    ⟨6111,2444,5334,53,2675313,55261186644488⟩,
    ⟨6111,2444,5341,53,2698117,55440346581946⟩,
    ⟨6111,2444,5348,53,2720920,55619789786763⟩,
    ⟨6111,2444,5355,53,2743724,55799515693331⟩,
    ⟨6111,2444,5362,53,2766527,55979523731242⟩,
    ⟨6111,2444,5368,53,2789331,56134040452793⟩,
    ⟨6645,2658,5834,57,2812134,78769439498522⟩,
    ⟨6645,2658,5842,57,2834938,79035259903042⟩,
    ⟨6645,2658,5849,57,2857742,79268207510548⟩,
    ⟨6645,2658,5856,57,2880546,79501485544924⟩,
    ⟨6645,2658,5864,57,2903349,79768492782212⟩,
    ⟨6645,2658,5871,57,2926153,80002476676970⟩,
    ⟨6645,2658,5879,57,2948956,80270288884138⟩,
    ⟨6645,2658,5886,57,2971760,80504975604254⟩,
    ⟨6645,2791,5927,59,2994563,88698725851647⟩,
    ⟨6645,2791,5935,59,3017367,88993902082044⟩,
    ⟨6645,2658,5890,56,3040171,81211854615887⟩,
    ⟨6645,2791,5932,58,3062975,89521105060464⟩,
    ⟨6645,2791,5939,58,3085778,89781560519969⟩,
    ⟨6645,2791,5947,58,3108582,90079656787849⟩,
    ⟨6645,2791,5954,58,3131385,90340868897100⟩,
    ⟨6645,2791,5962,58,3154189,90639827795810⟩,
    ⟨6645,2791,5969,58,3176992,90901792846274⟩,
    ⟨4888,2053,4387,42,3222600,26688600285492⟩,
    ⟨4888,2053,4398,42,3268207,26853655220360⟩,
    ⟨4888,2053,4409,42,3313814,27019178360994⟩,
    ⟨6645,2791,6006,57,3359421,92991385208571⟩,
    ⟨6111,2689,5567,54,3405029,73271692284288⟩,
    ⟨6111,2689,5581,54,3450636,73724322070574⟩,
    ⟨4888,2151,4472,43,3496243,30332724580891⟩,
    ⟨6645,2924,6084,58,3541850,104359021059925⟩,
    ⟨4277,1882,3924,37,3633065,18023247922047⟩,
    ⟨3590,1651,3330,32,3724279,9872495319600⟩,
    ⟨4888,2248,4543,43,3815494,34407746225079⟩,
    ⟨3590,1723,3362,32,3906708,11005240386833⟩,
    ⟨4277,2053,4022,38,3997923,22476071333748⟩,
    ⟨4277,2138,4065,39,4089137,24688275465966⟩,
    ⟨4888,2444,4654,44,4180352,42659686036713⟩,
    ⟨4888,2640,4725,46,4271566,50462634746193⟩,
    ⟨3590,1939,3468,33,4362781,14816994597304⟩,
    ⟨4888,2835,4797,47,4453995,59694389900451⟩,
    ⟨3590,2082,3528,34,4545210,17532107350222⟩,
    ⟨4888,3079,4898,49,4636424,72285386892137⟩]) (by decide +kernel)
theorem box14_23 : Contact.GridCertificate 132102 23 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6103,2441,5380,48,3149985,61218201384261⟩,
    ⟨6637,2655,5878,52,3261211,86808651323767⟩,
    ⟨6637,2655,5896,52,3316824,87464069465586⟩,
    ⟨6637,2655,5905,52,3344631,87793440344479⟩,
    ⟨6103,2441,5420,47,3372437,62879320907694⟩,
    ⟨6103,2441,5427,47,3400244,63079641627656⟩,
    ⟨6103,2441,5435,47,3428050,63308967563551⟩,
    ⟨6479,2721,5819,52,3455857,88776020405547⟩,
    ⟨6479,2721,5828,52,3483663,89114607917854⟩,
    ⟨6479,2721,5836,52,3511470,89416110915774⟩,
    ⟨6479,2721,5844,52,3539276,89718521726467⟩,
    ⟨5958,2502,5364,47,3567083,64301268178493⟩,
    ⟨5958,2502,5371,47,3594889,64507932488499⟩,
    ⟨5958,2502,5383,47,3650502,64863996553779⟩,
    ⟨5958,2502,5398,47,3706115,65310638821077⟩,
    ⟨6479,2721,5884,51,3761728,92018610175610⟩,
    ⟨4766,2002,4328,37,3817341,27057109243682⟩,
    ⟨5288,2221,4814,41,3872954,41305690019483⟩,
    ⟨6298,2771,5774,50,3928567,91840832853940⟩,
    ⟨6298,2771,5790,50,3984180,92467771798438⟩,
    ⟨6298,2771,5805,50,4039793,93059615628092⟩,
    ⟨6298,2771,5832,50,4151019,94129668303072⟩,
    ⟨5140,2262,4764,40,4262245,42216854869428⟩,
    ⟨3310,1523,3089,26,4373471,8003570262565⟩,
    ⟨3944,1814,3701,31,4484697,16369144721029⟩,
    ⟨4867,2336,4610,39,4595923,42012683356029⟩,
    ⟨2673,1283,2534,21,4707149,3843013267466⟩,
    ⟨6199,3471,6023,53,4818374,155734065250893⟩,
    ⟨6199,3471,6080,53,5040826,159363877578777⟩,
    ⟨6199,3471,6116,52,5263278,163521158410183⟩,
    ⟨6199,3471,6163,50,5708181,170626836173481⟩,
    ⟨5719,3603,5864,48,6153085,165671658170695⟩,
    ⟨5336,3709,5590,45,6597988,161395828723147⟩]) (by decide +kernel)
theorem box14_14 : Contact.GridCertificate 132102 14 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6110,2322,5105,51,1947911,47983028355570⟩,
    ⟨6645,2525,5570,55,2046142,67837770501985⟩,
    ⟨6645,2525,5600,55,2144373,68746385246500⟩,
    ⟨6110,2322,5165,50,2242604,49671182424685⟩,
    ⟨6645,2525,5641,54,2340835,70381340685037⟩,
    ⟨6110,2322,5203,49,2439066,50899618130446⟩,
    ⟨6645,2525,5683,53,2537297,72108757565618⟩,
    ⟨6645,2525,5713,53,2635528,73049597188618⟩,
    ⟨6110,2444,5297,50,2733759,58118807257285⟩,
    ⟨4888,1955,4260,40,2831990,24079854751030⟩,
    ⟨6645,2658,5815,54,2930221,83458884907538⟩,
    ⟨6110,2444,5362,49,3028452,60347697234777⟩,
    ⟨6645,2658,5855,53,3126683,85481300010468⟩,
    ⟨3589,1436,3166,28,3224914,7328921470777⟩,
    ⟨6110,2566,5461,50,3323145,68744773474570⟩,
    ⟨5422,2277,4863,44,3421376,43114607295442⟩,
    ⟨4888,2053,4392,39,3519607,28798508525599⟩,
    ⟨5422,2277,4890,43,3617838,44138802550060⟩,
    ⟨4277,1882,3899,35,3716069,18925488911907⟩,
    ⟨5422,2386,4959,44,3814300,49564897413779⟩,
    ⟨4277,1882,3915,34,3912531,19376558576387⟩,
    ⟨4277,1882,3934,34,4010762,19607570911583⟩,
    ⟨3589,1651,3328,29,4108993,10731063732298⟩,
    ⟨3589,1723,3368,30,4207224,11830840079276⟩,
    ⟨4277,2053,4014,35,4305455,24165490346871⟩,
    ⟨2978,1489,2825,25,4403686,6219105402236⟩,
    ⟨4277,2138,4079,36,4501917,26870025925018⟩,
    ⟨4888,2640,4732,43,4600148,54287209901723⟩,
    ⟨3589,2082,3503,32,4698379,18389249930261⟩,
    ⟨3589,2082,3521,32,4796610,18619577616461⟩,
    ⟨4888,2835,4802,43,4894841,64960792854994⟩,
    ⟨4132,2603,4127,38,4993072,39652643978103⟩]) (by decide +kernel)
theorem box15_17 : Contact.GridCertificate 132102 17 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨7106,2700,5993,54,2354175,96944750775950⟩,
    ⟨7106,2700,6025,54,2462310,98230582901806⟩,
    ⟨6507,2473,5538,49,2570446,69910232024291⟩,
    ⟨6507,2473,5568,49,2678581,70848070053821⟩,
    ⟨6507,2473,5576,48,2786717,71580984313224⟩,
    ⟨6924,2770,5995,53,2894852,102330104453778⟩,
    ⟨6924,2770,6028,53,3002987,103728316689236⟩,
    ⟨6341,2536,5539,48,3111122,73791146651240⟩,
    ⟨5831,2332,5118,44,3219258,53424950964077⟩,
    ⟨6341,2536,5577,47,3327393,75648822171759⟩,
    ⟨6924,2770,6114,51,3435528,108992158931985⟩,
    ⟨6924,2770,6146,51,3543663,110398590865426⟩,
    ⟨6752,2836,6048,51,3651799,110988723478014⟩,
    ⟨5046,2119,4541,38,3759934,34978552931844⟩,
    ⟨6183,2597,5579,46,3868069,79936656930145⟩,
    ⟨3980,1672,3595,29,3976204,13837993577936⟩,
    ⟨4924,2167,4495,37,4084340,36041449895376⟩,
    ⟨4439,1953,4064,33,4192475,24058711481687⟩,
    ⟨6465,3232,6068,53,4300610,141776827719024⟩,
    ⟨6465,3232,6075,52,4408745,143586726516840⟩,
    ⟨6465,3232,6107,52,4516881,145447447503188⟩,
    ⟨6465,3232,6111,51,4625016,147186814529693⟩,
    ⟨6465,3232,6134,50,4841286,150145836559752⟩,
    ⟨6054,3390,5891,50,5057557,148801344567576⟩,
    ⟨6054,3390,5922,49,5273827,152494618706627⟩,
    ⟨5637,3551,5683,48,5706368,151697901416433⟩]) (by decide +kernel)
theorem box15_20 : Contact.GridCertificate 132102 20 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6830,2869,5966,55,2867333,106537061880472⟩,
    ⟨6830,2869,6002,54,3092267,108877286058581⟩,
    ⟨6830,2869,6040,54,3204734,110589688329756⟩,
    ⟨6830,2869,6052,53,3317201,111943431926171⟩,
    ⟨6830,2869,6086,53,3429668,113502470913373⟩,
    ⟨6830,2869,6096,52,3542135,114854616147548⟩,
    ⟨6830,2869,6130,52,3654602,116440535058722⟩,
    ⟨6830,2869,6139,51,3767069,117829525773769⟩,
    ⟨6830,2869,6147,50,3879536,119242604698939⟩,
    ⟨5464,2295,4944,40,3992003,49401358395081⟩,
    ⟨6496,2988,5988,51,4104470,119812453721524⟩,
    ⟨6496,2988,5995,50,4216937,121311223842045⟩,
    ⟨6496,2988,6027,50,4329404,122910933848913⟩,
    ⟨6496,2988,6032,49,4441870,124401318862744⟩,
    ⟨6496,2988,6085,49,4666804,127098022671090⟩,
    ⟨6496,2988,6118,48,4891738,130163153648449⟩,
    ⟨6193,3096,5924,47,5116672,130358638547904⟩,
    ⟨5788,3241,5653,46,5341605,128387150835087⟩,
    ⟨5788,3241,5719,45,5791473,133814583479288⟩,
    ⟨5377,3388,5458,43,6241340,133068692353588⟩]) (by decide +kernel)
theorem box16_17 : Contact.GridCertificate 132102 17 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6011,2344,5133,44,2700871,56691633775449⟩,
    ⟨6011,2344,5211,43,3155703,59273380857551⟩,
    ⟨6011,2344,5248,42,3383119,60803006590685⟩,
    ⟨6011,2344,5277,41,3610535,62179439384206⟩,
    ⟨5789,2431,5144,41,3724243,62579464912823⟩,
    ⟨5789,2431,5171,41,3837951,63392082131798⟩,
    ⟨5789,2431,5198,41,3951659,64210229516961⟩,
    ⟨5789,2431,5199,40,4065366,64928866298611⟩,
    ⟨5789,2431,5225,40,4179074,65729012959547⟩,
    ⟨5789,2431,5252,40,4292782,66566825974244⟩,
    ⟨5789,2431,5266,39,4520198,67773823603007⟩,
    ⟨5518,2538,5144,40,4747614,68725407778919⟩,
    ⟨5518,2538,5165,39,4975029,70290702593643⟩,
    ⟨5272,2636,5033,39,5202445,70958399579425⟩,
    ⟨4941,2767,4806,38,5429861,70435559505170⟩,
    ⟨4941,2767,4853,37,5884692,73254468671727⟩]) (by decide +kernel)
theorem box16_9 : Contact.GridCertificate 132102 9 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6673,2602,5556,53,2006335,79194331676882⟩,
    ⟨6673,2602,5631,51,2414963,82604153728364⟩,
    ⟨6673,2602,5659,49,2619277,84575543949200⟩,
    ⟨6673,2602,5697,48,2823590,86551224384533⟩,
    ⟨6673,2602,5753,48,3027904,88663792998010⟩,
    ⟨6673,2602,5788,47,3232218,90641971354902⟩,
    ⟨6673,2602,5821,46,3436532,92637707335995⟩,
    ⟨6454,2711,5732,47,3640845,95542313508899⟩,
    ⟨6454,2711,5763,46,3845159,97675776309506⟩,
    ⟨6454,2711,5817,46,4049473,99937920897274⟩,
    ⟨6454,2711,5845,45,4253787,102081624027991⟩,
    ⟨6183,2844,5721,46,4458100,105069143082046⟩]) (by decide +kernel)
theorem box12_37 : Contact.GridCertificate 132102 37 12 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨5938,2969,5933,51,5369619,104701657750420⟩,
    ⟨5409,3029,5499,46,5850799,96263984346581⟩,
    ⟨4900,3087,5157,41,6813158,91748135976039⟩,
    ⟨4506,3132,4864,36,7775517,88977403504545⟩,
    ⟨4219,3164,4649,32,8737876,87889546585926⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitElevate0

section UnitElevate1
noncomputable section
namespace Pine71.Biv
theorem box13_12 : Contact.GridCertificate 132102 12 13 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6646,2525,5534,60,1764981,61795733970760⟩,
    ⟨6112,2323,5143,55,1944522,45422366528245⟩,
    ⟨6112,2323,5177,54,2124064,46412167672018⟩,
    ⟨6646,2525,5652,58,2213835,65756743617390⟩,
    ⟨6112,2323,5220,53,2303605,47645177455926⟩,
    ⟨6646,2525,5695,57,2393376,67372985163970⟩,
    ⟨6646,2525,5713,57,2438262,67898798904612⟩,
    ⟨6646,2658,5755,59,2483147,75185164011258⟩,
    ⟨6112,2445,5303,54,2528033,54136419100761⟩,
    ⟨6112,2445,5317,54,2572918,54489156567634⟩,
    ⟨6112,2445,5330,54,2617803,54817702199206⟩,
    ⟨6646,2658,5799,58,2662688,77092045786832⟩,
    ⟨6646,2658,5814,58,2707574,77583795168088⟩,
    ⟨6112,2445,5355,53,2752459,55840860035193⟩,
    ⟨6112,2445,5365,53,2774902,56098180283240⟩,
    ⟨6112,2445,5372,53,2797344,56278643864421⟩,
    ⟨6646,2658,5837,57,2819787,78865553453717⟩,
    ⟨6646,2658,5845,57,2842229,79131410162366⟩,
    ⟨6646,2658,5852,57,2864672,79364386493733⟩,
    ⟨6646,2658,5859,57,2887115,79597690369198⟩,
    ⟨6646,2658,5867,57,2909558,79864723555545⟩,
    ⟨6646,2658,5874,57,2932000,80098726972832⟩,
    ⟨6646,2658,5881,57,2954443,80333055740825⟩,
    ⟨6646,2791,5922,59,2976885,88508577181157⟩,
    ⟨6646,2791,5929,59,2999328,88766416783014⟩,
    ⟨6646,2791,5937,59,3021770,89061519245446⟩,
    ⟨6112,2567,5462,54,3044213,63876975410472⟩,
    ⟨6646,2791,5934,58,3066656,89590267427935⟩,
    ⟨6646,2791,5945,58,3111541,89999638602697⟩,
    ⟨6646,2791,5960,58,3156427,90559263187376⟩,
    ⟨6112,2567,5488,53,3201312,65140035985571⟩,
    ⟨4889,2053,4393,42,3246198,26777158112927⟩,
    ⟨4889,2053,4404,42,3291083,26942380333199⟩,
    ⟨6646,2791,5999,57,3335968,92719770510601⟩,
    ⟨6112,2689,5560,54,3380853,73038903401951⟩,
    ⟨6112,2689,5574,54,3425739,73490542928639⟩,
    ⟨6112,2689,5588,54,3470624,73943408110163⟩,
    ⟨3590,1580,3280,31,3560394,8851791120879⟩,
    ⟨3590,1580,3296,31,3650165,8957847458417⟩,
    ⟨3590,1651,3333,32,3739935,9893073064510⟩,
    ⟨2979,1370,2767,26,3829706,4734842275094⟩,
    ⟨4889,2347,4591,44,3919477,38031366682530⟩,
    ⟨2979,1430,2799,26,4099018,5308032726803⟩,
    ⟨2979,1609,2874,28,4278559,6898284664014⟩,
    ⟨2979,1728,2927,29,4458100,8158293109081⟩]) (by decide +kernel)
theorem box14_22 : Contact.GridCertificate 132102 22 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6638,2655,5829,53,3016422,84399765210597⟩,
    ⟨5417,2167,4777,43,3126204,37874383778446⟩,
    ⟨6104,2442,5388,48,3181095,61488633151977⟩,
    ⟨6638,2655,5871,52,3235986,86550437529499⟩,
    ⟨6638,2655,5887,52,3290877,87131767738511⟩,
    ⟨6638,2655,5904,52,3345768,87753143789720⟩,
    ⟨6638,2655,5914,52,3373214,88119763449637⟩,
    ⟨6104,2442,5428,47,3400659,63156690461549⟩,
    ⟨6104,2564,5475,49,3428105,69703846369379⟩,
    ⟨6104,2564,5482,49,3455550,69923538849976⟩,
    ⟨6104,2564,5495,49,3510441,70332442260239⟩,
    ⟨6638,2788,5986,53,3565332,99045390877914⟩,
    ⟨6104,2564,5503,48,3620223,71225829809376⟩,
    ⟨6104,2564,5518,48,3675114,71705217268931⟩,
    ⟨6638,2788,6013,52,3730005,100995231139127⟩,
    ⟨6638,2788,6029,52,3784896,101657213686877⟩,
    ⟨5417,2275,4923,42,3839787,45293443121790⟩,
    ⟨6572,2892,6034,53,3894678,108533791190040⟩,
    ⟨6044,2659,5547,48,3949569,78045172499150⟩,
    ⟨6044,2659,5562,48,4004460,78565030518065⟩,
    ⟨6044,2659,5587,48,4114242,79438000196254⟩,
    ⟨5364,2360,4969,42,4224024,49843511528591⟩,
    ⟨6398,2943,5979,51,4333806,111877171596466⟩,
    ⟨6398,2943,6011,51,4443588,113352817155718⟩,
    ⟨5087,2442,4815,41,4553370,49926788502568⟩,
    ⟨2794,1341,2645,22,4663152,4568339607877⟩,
    ⟨4470,2235,4274,36,4772934,33130487718666⟩,
    ⟨3282,1641,3143,26,4882716,9719179636283⟩,
    ⟨6003,3782,5958,54,4992498,177925507716771⟩,
    ⟨6003,3782,5962,53,5102280,180281147431451⟩,
    ⟨6003,3782,6017,53,5321844,184332481182310⟩,
    ⟨6003,3782,6051,52,5541408,189098566940645⟩,
    ⟨6003,3782,6092,50,5980536,197090910748169⟩,
    ⟨5609,3898,5854,48,6419664,193200924409598⟩]) (by decide +kernel)
theorem box14_11 : Contact.GridCertificate 132102 11 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨7258,2758,5964,63,1547219,90798735350686⟩,
    ⟨6647,2526,5465,57,1641118,64133333531305⟩,
    ⟨6647,2526,5495,57,1735018,65011535557810⟩,
    ⟨6647,2526,5509,56,1828917,65721129431008⟩,
    ⟨6647,2526,5539,56,1922817,66613013281937⟩,
    ⟨6112,2323,5113,51,2016716,48201821119374⟩,
    ⟨6647,2526,5583,55,2110616,68273714487629⟩,
    ⟨6112,2323,5152,50,2204515,49397572985544⟩,
    ⟨6112,2323,5179,50,2298415,50040133615028⟩,
    ⟨6647,2526,5655,54,2392314,70857923963928⟩,
    ⟨6112,2323,5215,49,2486214,51226412672061⟩,
    ⟨6647,2526,5695,53,2580113,72530701561731⟩,
    ⟨6647,2659,5753,55,2674013,80789933945864⟩,
    ⟨4890,1956,4246,40,2767912,23905156795318⟩,
    ⟨6112,2445,5334,50,2861811,59164189957746⟩,
    ⟨5425,2170,4751,44,2955710,37124210765657⟩,
    ⟨4278,1711,3752,34,3049610,14490613705674⟩,
    ⟨6647,2659,5861,53,3143509,85748759059879⟩,
    ⟨4278,1797,3806,35,3237409,16299284239549⟩,
    ⟨4890,2054,4372,40,3331308,28193538890212⟩,
    ⟨3591,1508,3219,29,3425208,8270519439663⟩,
    ⟨4278,1797,3841,34,3519107,16876358321331⟩,
    ⟨4278,1882,3880,35,3613006,18695019487773⟩,
    ⟨4278,1882,3898,35,3706905,18908866002054⟩,
    ⟨3591,1580,3280,29,3800805,9486822636837⟩,
    ⟨4890,2249,4520,41,3894704,36114480242183⟩,
    ⟨5425,2496,5027,45,3988604,55413632088676⟩,
    ⟨4278,2053,3995,36,4082503,23531951484458⟩,
    ⟨4890,2347,4584,41,4176403,40681011169409⟩,
    ⟨4278,2139,4058,37,4270302,26158566240640⟩,
    ⟨3591,1939,3446,32,4364201,15300948849746⟩,
    ⟨4890,2641,4699,43,4458100,53363581097125⟩]) (by decide +kernel)
theorem box15_16 : Contact.GridCertificate 132102 16 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6592,2505,5540,51,2220611,70784972999816⟩,
    ⟨5380,2044,4533,41,2327302,31697102721257⟩,
    ⟨6592,2505,5576,50,2433994,72352241243175⟩,
    ⟨6592,2505,5607,50,2540685,73350467131648⟩,
    ⟨5380,2044,4584,40,2647377,32837569227044⟩,
    ⟨6592,2505,5646,49,2754068,75094871997474⟩,
    ⟨6592,2505,5676,49,2860760,76080990368568⟩,
    ⟨5244,2098,4554,40,2967451,33905429833720⟩,
    ⟨5909,2364,5157,45,3074143,55408307084990⟩,
    ⟨4136,1654,3619,31,3180834,13416105351424⟩,
    ⟨5909,2364,5191,44,3287526,56786700737435⟩,
    ⟨5244,2098,4629,39,3394217,35631880974391⟩,
    ⟨5115,2148,4556,39,3500909,35825325499819⟩,
    ⟨6844,2874,6124,52,3607600,116527399283777⟩,
    ⟨6268,2633,5623,47,3714291,82970145238684⟩,
    ⟨5115,2148,4604,38,3820982,37167720065978⟩,
    ⟨4611,1937,4165,34,3927674,24834109600497⟩,
    ⟨4993,2197,4559,38,4034365,37888870843819⟩,
    ⟨4501,1980,4125,34,4141057,25300148779411⟩,
    ⟨4395,2022,4067,34,4247748,25440541410808⟩,
    ⟨5494,2527,5096,42,4354440,62941922725100⟩,
    ⟨3846,1769,3575,29,4461131,15245991701439⟩,
    ⟨3758,1804,3527,29,4567822,15316839252624⟩,
    ⟨6149,3443,5918,52,4674513,152051475768735⟩,
    ⟨6149,3443,5970,52,4887896,155324220801729⟩,
    ⟨6149,3443,6003,51,5101279,159175327740380⟩,
    ⟨6149,3443,6033,50,5314662,162978547045838⟩,
    ⟨5729,3609,5752,49,5528044,159744824177788⟩]) (by decide +kernel)
theorem box15_21 : Contact.GridCertificate 132102 21 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨7016,2736,6081,52,3002341,104311588708569⟩,
    ⟨7016,2736,6122,51,3230163,106821531370670⟩,
    ⟨6743,2832,5976,52,3344074,106631580412899⟩,
    ⟨6743,2832,6010,52,3457985,108136715060726⟩,
    ⟨6743,2832,6020,51,3571896,109454285683640⟩,
    ⟨6743,2832,6053,51,3685806,110938240138483⟩,
    ⟨6743,2832,6062,50,3799717,112295653161891⟩,
    ⟨6743,2832,6095,50,3913628,113807875883106⟩,
    ⟨6743,2832,6127,50,4027539,115283460289602⟩,
    ⟨6743,2832,6134,49,4141449,116655225614357⟩,
    ⟨6743,2832,6166,49,4255360,118153244059769⟩,
    ⟨6409,2948,5949,49,4369271,116976066682392⟩,
    ⟨6409,2948,5981,49,4483182,118525772454000⟩,
    ⟨6409,2948,5985,48,4597092,119955394476399⟩,
    ⟨6409,2948,6037,48,4824914,122530155879964⟩,
    ⟨6107,3054,5845,47,5052735,122579895024870⟩,
    ⟨6107,3054,5874,46,5280557,125562516638952⟩,
    ⟨5704,3194,5603,45,5508378,123368090433068⟩,
    ⟨5296,3336,5368,44,5964021,121813377701920⟩,
    ⟨5296,3336,5406,42,6419664,127593793866351⟩]) (by decide +kernel)
theorem box16_16 : Contact.GridCertificate 132102 16 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6085,2373,5168,45,2562976,58567293759782⟩,
    ⟨6085,2373,5249,44,3012032,61282364259266⟩,
    ⟨6085,2373,5287,43,3236560,62859457691670⟩,
    ⟨6085,2373,5318,42,3461088,64306583215179⟩,
    ⟨5865,2463,5209,43,3573352,64941237631462⟩,
    ⟨5865,2463,5213,42,3685616,65682436958108⟩,
    ⟨5865,2463,5240,42,3797880,66523391013728⟩,
    ⟨5865,2463,5243,41,3910144,67297674124901⟩,
    ⟨5865,2463,5269,41,4022408,68122276233460⟩,
    ⟨5865,2463,5296,41,4134672,68983497170128⟩,
    ⟨5865,2463,5296,40,4246936,69741517118717⟩,
    ⟨5594,2573,5146,41,4359200,69894283434628⟩,
    ⟨5594,2573,5189,41,4583728,71336600108529⟩,
    ⟨5594,2573,5212,40,4808256,72985501617574⟩,
    ⟨5346,2673,5079,40,5032784,73692262931099⟩,
    ⟨5346,2673,5099,39,5257312,75420977947126⟩,
    ⟨5015,2808,4871,38,5481840,75101290045359⟩,
    ⟨4675,2945,4669,38,5706368,73742059463519⟩]) (by decide +kernel)
theorem box16_7 : Contact.GridCertificate 132102 7 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6862,2676,5618,55,1718993,84783311450412⟩,
    ⟨6862,2676,5706,53,2116070,88848794697704⟩,
    ⟨6862,2676,5757,52,2314608,91280489601222⟩,
    ⟨6862,2676,5799,51,2513146,93444154530106⟩,
    ⟨6862,2676,5838,50,2711685,95583941051915⟩,
    ⟨6862,2676,5875,49,2910223,97726355593642⟩,
    ⟨6862,2676,5931,49,3108761,100037414798679⟩,
    ⟨6862,2676,5965,48,3307299,102187221570879⟩,
    ⟨6644,2790,5877,49,3505838,105656060501076⟩,
    ⟨6644,2790,5910,48,3704376,108008654928090⟩,
    ⟨6644,2790,5940,47,3902914,110333418475575⟩,
    ⟨6644,2790,5993,47,4101452,112758171572872⟩]) (by decide +kernel)
theorem box11_35 : Contact.GridCertificate 132102 35 11 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6093,3046,6011,56,4736034,104395957050686⟩,
    ⟨5804,3134,5770,54,4847869,102399406424974⟩,
    ⟨5804,3134,5804,54,4959704,103907932179659⟩,
    ⟨5804,3134,5808,53,5071538,105324408355924⟩,
    ⟨5944,3448,6002,55,5183373,136921980764945⟩,
    ⟨5944,3448,6005,54,5295207,138753366938911⟩,
    ⟨5852,4067,6026,55,5518876,197050801551980⟩,
    ⟨5852,4067,6010,51,5966214,206388635407375⟩,
    ⟨5852,4067,6026,48,6413552,217066470797469⟩,
    ⟨5476,4107,5979,48,7308228,215720009697829⟩,
    ⟨5476,4107,6028,44,8202904,234422724792762⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitElevate1

section UnitElevate2
noncomputable section
namespace Pine71.Biv
theorem box14_20 : Contact.GridCertificate 132102 20 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6639,2523,5735,52,2749294,74122919687702⟩,
    ⟨6639,2656,5798,54,2856188,82764520100685⟩,
    ⟨6105,2442,5345,49,2963083,59798705493931⟩,
    ⟨6639,2656,5839,53,3069977,84810005267783⟩,
    ⟨5418,2167,4775,43,3123425,37831456845608⟩,
    ⟨5418,2167,4788,43,3176872,38085667904262⟩,
    ⟨6639,2656,5869,52,3230319,86532862985967⟩,
    ⟨6639,2656,5885,52,3283766,87115492025233⟩,
    ⟨6639,2656,5900,52,3337213,87663458702152⟩,
    ⟨6105,2564,5462,49,3390660,69287324956653⟩,
    ⟨6105,2564,5477,49,3444107,69756561220750⟩,
    ⟨6105,2564,5492,49,3497554,70228135092523⟩,
    ⟨6639,2788,5982,53,3551002,98869442238550⟩,
    ⟨6639,2788,5998,53,3604449,99521639739246⟩,
    ⟨6105,2564,5514,48,3657896,71568841797688⟩,
    ⟨6105,2564,5529,48,3711343,72048822471384⟩,
    ⟨6639,2788,6024,52,3764790,101436806562555⟩,
    ⟨4884,2051,4437,38,3818237,29822666597628⟩,
    ⟨6105,2686,5593,49,3871684,80486373432601⟩,
    ⟨6639,2921,6092,53,3925131,113359373610058⟩,
    ⟨5418,2384,4987,43,4032026,50744520454964⟩,
    ⟨2976,1309,2738,23,4138920,4640716141876⟩,
    ⟨4884,2247,4546,39,4245814,37515424497541⟩,
    ⟨4273,1966,3995,34,4352708,22236609177434⟩,
    ⟨2976,1428,2805,24,4459603,5745128399450⟩,
    ⟨4884,2344,4616,39,4566497,42430723910161⟩,
    ⟨3587,1794,3417,29,4673391,13553508766557⟩,
    ⟨3587,1794,3435,29,4780285,13729557699692⟩,
    ⟨3449,1862,3350,29,4887180,13884713360444⟩,
    ⟨4697,2536,4571,39,4994074,48505669481113⟩,
    ⟨3300,1914,3246,28,5100968,13811899445240⟩,
    ⟨3932,2281,3876,33,5207862,28242985168167⟩,
    ⟨4986,2892,4945,42,5314757,74101588979262⟩,
    ⟨4264,2686,4284,37,5421651,47485388572370⟩,
    ⟨4730,2980,4776,41,5528545,72914648413997⟩,
    ⟨4264,2686,4296,36,5635439,48644694593484⟩,
    ⟨5673,4538,5844,51,5742334,253174423687937⟩,
    ⟨5673,4538,5842,50,5849228,256357469886334⟩,
    ⟨5932,4449,5763,41,6063016,272246740962566⟩]) (by decide +kernel)
theorem box14_16 : Contact.GridCertificate 132102 16 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6108,2321,5162,50,2215038,49564717844651⟩,
    ⟨6643,2524,5638,54,2316157,70242194022724⟩,
    ⟨6108,2321,5199,49,2417276,50765147201626⟩,
    ⟨6643,2524,5679,53,2518395,71935223944705⟩,
    ⟨6643,2524,5709,53,2619514,72875237213140⟩,
    ⟨6108,2321,5263,48,2720633,52679151312649⟩,
    ⟨6108,2443,5322,50,2821752,58758175963228⟩,
    ⟨6643,2657,5812,54,2922870,83301691907813⟩,
    ⟨6108,2443,5360,49,3023989,60250309835272⟩,
    ⟨6643,2657,5854,53,3125108,85392286508440⟩,
    ⟨6643,2657,5874,53,3175668,86110893903395⟩,
    ⟨6108,2443,5401,48,3226227,61886720952360⟩,
    ⟨6108,2443,5414,48,3276786,62253102935298⟩,
    ⟨6643,2790,5937,54,3327345,96384123937738⟩,
    ⟨6108,2565,5460,49,3377905,69260618559681⟩,
    ⟨6108,2565,5474,49,3428464,69699254606096⟩,
    ⟨6108,2565,5497,49,3529583,70422697867280⟩,
    ⟨5421,2277,4893,43,3630702,44210956645364⟩,
    ⟨4887,2150,4459,40,3731820,32356157089176⟩,
    ⟨5421,2385,4963,44,3832939,49631366082976⟩,
    ⟨4276,1881,3918,34,3934058,19395706209457⟩,
    ⟨4276,1881,3938,34,4035177,19639117542867⟩,
    ⟨3588,1650,3331,29,4136295,10744174609712⟩,
    ⟨3588,1650,3348,29,4237414,10878880097983⟩,
    ⟨4276,2052,4020,35,4338533,24236845248231⟩,
    ⟨4276,2052,4040,35,4439652,24534033209731⟩,
    ⟨5421,2710,5162,45,4540770,69780800617451⟩,
    ⟨3588,1938,3466,31,4641889,15803401477237⟩,
    ⟨4887,2639,4738,42,4743008,55177568601757⟩,
    ⟨4197,2434,4115,37,4844127,35072787472522⟩,
    ⟨4797,2782,4719,42,4945245,60662995446951⟩,
    ⟨4197,2434,4128,36,5046364,35924846902416⟩,
    ⟨5059,3187,5077,46,5147483,91044097971982⟩,
    ⟨5059,3187,5073,45,5248602,92123339176535⟩,
    ⟨5059,3187,5099,45,5349720,93262540086053⟩]) (by decide +kernel)
theorem box14_12 : Contact.GridCertificate 132102 12 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6646,2525,5496,57,1680783,64998820614306⟩,
    ⟨6646,2525,5496,56,1776126,65291912806568⟩,
    ⟨6646,2525,5526,56,1871470,66180755179595⟩,
    ⟨6646,2525,5556,56,1966813,67075822121353⟩,
    ⟨5424,2061,4547,45,2062157,30069408118153⟩,
    ⟨6646,2525,5598,55,2157500,68681334080568⟩,
    ⟨6112,2323,5166,50,2252843,49731586150975⟩,
    ⟨6646,2525,5641,54,2348186,70377069403279⟩,
    ⟨6112,2323,5204,49,2443530,50961794519778⟩,
    ⟨6646,2525,5683,53,2538873,72104476498700⟩,
    ⟨6646,2525,5712,53,2634216,73013201099926⟩,
    ⟨4889,1956,4237,40,2729559,23781248023176⟩,
    ⟨4889,1956,4259,40,2824903,24087067017946⟩,
    ⟨5424,2170,4742,44,2920246,36953177600250⟩,
    ⟨4889,1956,4283,39,3015589,24655062066634⟩,
    ⟨4278,1711,3764,34,3110932,14605341717733⟩,
    ⟨5424,2278,4830,45,3206276,42036472099836⟩,
    ⟨6112,2567,5456,50,3301619,68632603242601⟩,
    ⟨5424,2278,4858,44,3396962,43037142717372⟩,
    ⟨4278,1797,3836,34,3492305,16823462032111⟩,
    ⟨4889,2053,4408,39,3587649,29053364090149⟩,
    ⟨4278,1882,3894,35,3682992,18862835931051⟩,
    ⟨3590,1580,3275,29,3778335,9452193548637⟩,
    ⟨3590,1651,3313,30,3873678,10436680161611⟩,
    ⟨4278,1968,3949,35,3969022,21327167901062⟩,
    ⟨4278,1968,3968,35,4064365,21579717912909⟩,
    ⟨3590,1723,3361,30,4159708,11767169614311⟩,
    ⟨4889,2347,4602,41,4255051,41079171583807⟩,
    ⟨5424,2712,5142,46,4350395,68354115790022⟩,
    ⟨3590,1939,3460,32,4445738,15456943427289⟩,
    ⟨4889,2640,4719,43,4541081,53890643866640⟩,
    ⟨4889,2836,4767,44,4636424,62947097032395⟩]) (by decide +kernel)
theorem box15_15 : Contact.GridCertificate 132102 15 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6644,2525,5553,52,2087047,71836594063859⟩,
    ⟨6109,2321,5116,47,2192295,51799750472906⟩,
    ⟨6109,2321,5144,47,2297543,52504812914388⟩,
    ⟨6644,2525,5621,51,2402790,74442217423451⟩,
    ⟨6644,2525,5632,50,2508038,75253554167954⟩,
    ⟨6644,2525,5662,50,2613285,76246508353247⟩,
    ⟨6644,2525,5692,50,2718533,77247688121029⟩,
    ⟨6644,2525,5702,49,2823780,78099429275156⟩,
    ⟨6513,2605,5650,50,2929028,80343870914310⟩,
    ⟨6513,2605,5680,50,3034275,81399318972565⟩,
    ⟨5315,2126,4644,40,3139523,36492004085601⟩,
    ⟨5989,2396,5258,45,3244770,59632110949688⟩,
    ⟨4192,1677,3689,31,3350018,14442463410058⟩,
    ⟨5315,2126,4694,39,3455265,37833789107405⟩,
    ⟨4091,1718,3651,31,3560513,14738670779051⟩,
    ⟨5187,2179,4645,39,3665760,38643292777238⟩,
    ⟨4675,1964,4204,35,3771008,25789856604237⟩,
    ⟨5064,2228,4600,39,3876255,39364890788139⟩,
    ⟨3433,1442,3102,25,3981503,7652377484890⟩,
    ⟨3994,1757,3647,30,4086750,15567242707946⟩,
    ⟨5064,2228,4645,38,4191998,40801490675716⟩,
    ⟨4459,2051,4123,34,4297245,27083461716287⟩,
    ⟨4459,2051,4143,34,4402493,27406222601476⟩,
    ⟨5925,2844,5552,46,4507740,94366196418826⟩,
    ⟨6245,3497,6024,54,4612988,160625642478738⟩,
    ⟨6245,3497,6029,53,4718235,162643421822303⟩,
    ⟨6245,3497,6051,52,4928730,165878330118060⟩,
    ⟨6245,3497,6083,51,5139225,169927257643642⟩,
    ⟨5823,3668,5833,51,5349720,167004465893217⟩]) (by decide +kernel)
theorem box15_18 : Contact.GridCertificate 132102 18 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨7013,2945,6011,57,2487739,112548223445825⟩,
    ⟨6424,2441,5469,48,2597318,66600935342807⟩,
    ⟨6424,2441,5499,48,2706897,67506415831967⟩,
    ⟨7015,2666,6027,52,2816476,97190815902553⟩,
    ⟨6424,2441,5536,47,2926056,69112870815152⟩,
    ⟨6834,2734,5954,52,3035635,98831692610774⟩,
    ⟨6258,2503,5469,47,3145214,70296918332396⟩,
    ⟨6834,2734,5997,51,3254793,101335066752887⟩,
    ⟨6834,2734,6029,51,3364373,102670353211547⟩,
    ⟨6258,2503,5534,46,3473952,72976220189003⟩,
    ⟨6258,2503,5563,46,3583531,73920132468562⟩,
    ⟨6101,2562,5474,46,3693110,74272078854183⟩,
    ⟨4979,2091,4478,37,3802689,33300479051530⟩,
    ⟨3927,1649,3546,29,3912268,13015864327395⟩,
    ⟨6677,3071,6119,52,4021847,132308142057100⟩,
    ⟨6677,3071,6127,51,4131426,133999274744580⟩,
    ⟨5472,2408,5029,41,4241006,56005127400169⟩,
    ⟨6372,3186,5990,52,4350585,134675032333059⟩,
    ⟨6372,3186,5996,51,4460164,136374089541541⟩,
    ⟨6372,3186,6028,51,4569743,138162871789733⟩,
    ⟨6372,3186,6052,50,4788901,140992573205486⟩,
    ⟨6372,3186,6084,49,5008059,144410056277934⟩,
    ⟨5963,3339,5843,49,5227218,142892927585763⟩,
    ⟨5963,3339,5839,47,5446376,146197694464054⟩,
    ⟨5548,3495,5598,46,5884692,145102934174477⟩]) (by decide +kernel)
theorem box16_18 : Contact.GridCertificate 132102 18 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨5937,2315,5093,43,2838767,54735468215981⟩,
    ⟨5937,2315,5122,42,3069071,55938722189934⟩,
    ⟨5937,2315,5177,42,3299374,57431090055679⟩,
    ⟨5937,2315,5207,41,3529678,58751343869100⟩,
    ⟨5715,2400,5092,41,3759981,59520824255004⟩,
    ⟨5715,2400,5102,40,3875133,60433377022971⟩,
    ⟨5715,2400,5129,40,3990285,61222324043131⟩,
    ⟨5715,2400,5155,40,4105437,61988726989031⟩,
    ⟨5715,2400,5155,39,4220588,62686206727138⟩,
    ⟨5715,2400,5181,39,4335740,63464202252507⟩,
    ⟨5715,2400,5207,39,4450892,64248927708304⟩,
    ⟨5445,2505,5047,39,4681195,64662947140181⟩,
    ⟨5445,2505,5099,39,4911499,66306940464713⟩,
    ⟨5199,2600,4936,38,5141802,66667214852420⟩,
    ⟨5199,2600,4986,38,5372106,68331738340998⟩,
    ⟨4870,2727,4759,37,5602409,67706766006357⟩,
    ⟨4534,2856,4557,36,6063016,67246055276569⟩]) (by decide +kernel)
theorem box16_11 : Contact.GridCertificate 132102 11 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6494,2533,5457,50,2293677,73229884917269⟩,
    ⟨6494,2533,5484,48,2503767,74959971847447⟩,
    ⟨6494,2533,5522,47,2713856,76749915454224⟩,
    ⟨6494,2533,5578,47,2923945,78683958306854⟩,
    ⟨6494,2533,5613,46,3134034,80483166530466⟩,
    ⟨6494,2533,5647,45,3344124,82328887117399⟩,
    ⟨6274,2635,5557,46,3554213,84492066395316⟩,
    ⟨6274,2635,5589,45,3764302,86462136154547⟩,
    ⟨6274,2635,5618,44,3974391,88405483729227⟩,
    ⟨6274,2635,5671,44,4184481,90466991140619⟩,
    ⟨6003,2761,5520,44,4394570,92589929905930⟩,
    ⟨6003,2761,5573,44,4604659,94782011089104⟩,
    ⟨5753,2876,5440,44,4814748,96520583175200⟩]) (by decide +kernel)
theorem box13_35 : Contact.GridCertificate 132102 35 13 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨5550,2553,5351,45,4870159,65580429246256⟩,
    ⟨5201,2600,5086,43,5116119,61550260003722⟩,
    ⟨5201,2600,5111,42,5362079,63156391225255⟩,
    ⟨4752,2661,4737,39,5608038,57281801844127⟩,
    ⟨4752,2661,4798,38,6099957,60100675795923⟩,
    ⟨4318,2720,4429,34,6591876,55193211204858⟩,
    ⟨3981,2767,4269,32,7575714,54006963679655⟩,
    ⟨3981,2767,4295,29,8559552,58722177239138⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitElevate2

section UnitElevate3
noncomputable section
namespace Pine71.Biv
theorem box14_18 : Contact.GridCertificate 132102 18 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6641,2524,5673,53,2482166,71752097204556⟩,
    ⟨5420,2060,4651,43,2586173,32220692938930⟩,
    ⟨6107,2321,5257,48,2690180,52534529531311⟩,
    ⟨6107,2443,5317,50,2794186,58626959779324⟩,
    ⟨6641,2656,5806,54,2898193,83038774679649⟩,
    ⟨6107,2443,5355,49,3002199,60117085228948⟩,
    ⟨6641,2656,5848,53,3106206,85124227288753⟩,
    ⟨5420,2168,4784,43,3158209,38037950349835⟩,
    ⟨6107,2443,5396,48,3210212,61751461969386⟩,
    ⟨6641,2656,5879,52,3262216,86890495607540⟩,
    ⟨6641,2656,5894,52,3314219,87437345521755⟩,
    ⟨6641,2789,5948,54,3366222,96769481421204⟩,
    ⟨6107,2565,5471,49,3418225,69612798302471⟩,
    ⟨6107,2565,5485,49,3470229,70052932391236⟩,
    ⟨6107,2565,5500,49,3522232,70525969793987⟩,
    ⟨6641,2789,5990,53,3574235,99252146371852⟩,
    ⟨5420,2276,4896,43,3626238,44245423827571⟩,
    ⟨5420,2276,4909,43,3678242,44534320210447⟩,
    ⟨6641,2789,6015,52,3730245,101124139695212⟩,
    ⟨4885,2052,4437,38,3834251,29847900724634⟩,
    ⟨4275,1881,3918,34,3938258,19398992233217⟩,
    ⟨4275,1881,3938,34,4042264,19642768918577⟩,
    ⟨3587,1650,3332,29,4146271,10754577284505⟩,
    ⟨5420,2493,5065,44,4250277,56986061528529⟩,
    ⟨4275,2052,4022,35,4354284,24274018973602⟩,
    ⟨4275,2052,4043,35,4458290,24586003638590⟩,
    ⟨5420,2710,5167,45,4562297,69972604791338⟩,
    ⟨4275,2138,4083,35,4666303,27370659360833⟩,
    ⟨4243,2291,4106,36,4770310,31415118691703⟩,
    ⟨4849,2618,4713,41,4874316,54329273745391⟩,
    ⟨4062,2356,3986,35,4978323,31285215013323⟩,
    ⟨4062,2356,4007,35,5082329,31686866519755⟩,
    ⟨4062,2356,4028,35,5186336,32090352546537⟩,
    ⟨4409,2778,4424,39,5290342,53436794254483⟩,
    ⟨4891,3081,4925,43,5394349,81971541254765⟩,
    ⟨5512,3473,5564,48,5498355,134004765534375⟩,
    ⟨5512,3473,5560,47,5602362,135585560356103⟩,
    ⟨5640,4794,5711,48,5706368,276961733638908⟩]) (by decide +kernel)
theorem box14_21 : Contact.GridCertificate 132102 21 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6104,2442,5325,49,2882858,59249719023783⟩,
    ⟨6104,2442,5356,49,2991196,60105606199352⟩,
    ⟨6638,2655,5849,53,3099534,85111349780792⟩,
    ⟨5418,2167,4784,43,3153703,38009210624896⟩,
    ⟨6638,2655,5862,52,3207872,86220309225802⟩,
    ⟨6638,2655,5878,52,3262042,86800260160204⟩,
    ⟨6638,2655,5894,52,3316211,87383642087954⟩,
    ⟨6638,2655,5910,52,3370380,87969119946594⟩,
    ⟨6104,2564,5471,49,3424549,69573427447150⟩,
    ⟨6104,2564,5486,49,3478718,70043885317153⟩,
    ⟨6104,2564,5501,49,3532887,70516660622800⟩,
    ⟨6638,2788,5992,53,3587056,99283325151944⟩,
    ⟨6104,2564,5509,48,3641225,71413147324639⟩,
    ⟨6104,2564,5524,48,3695395,71892880736331⟩,
    ⟨6638,2788,6018,52,3749564,101195164856839⟩,
    ⟨6638,2788,6034,52,3803733,101857383133879⟩,
    ⟨4883,2051,4445,38,3857902,29956674154607⟩,
    ⟨6638,2921,6087,53,3912071,113140810189710⟩,
    ⟨5418,2384,4976,43,3966240,50473820029574⟩,
    ⟨5418,2384,4997,43,4074578,50999814824636⟩,
    ⟨2976,1309,2744,23,4182916,4666139453867⟩,
    ⟨4273,1966,3983,34,4291254,22075782478132⟩,
    ⟨5418,2492,5075,43,4399592,57907192309305⟩,
    ⟨3586,1650,3364,28,4507930,11210715548110⟩,
    ⟨5327,2557,5060,43,4616269,60511989161566⟩,
    ⟨4684,2342,4476,38,4724607,39735049278689⟩,
    ⟨2854,1427,2738,23,4832945,5517189760187⟩,
    ⟨4465,2411,4332,37,4941283,39361766524139⟩,
    ⟨3907,2110,3800,32,5049621,23348239690729⟩,
    ⟨4734,2746,4663,40,5157959,59118758432805⟩,
    ⟨5910,4107,5972,54,5266297,211117323728510⟩,
    ⟨5910,4107,5974,53,5374635,213860339604852⟩,
    ⟨5910,4107,5962,51,5591312,218309377652660⟩,
    ⟨5910,4107,5957,49,5807988,223840127052657⟩,
    ⟨5606,4204,5911,51,6241340,221500455568627⟩]) (by decide +kernel)
theorem box10_32 : Contact.GridCertificate 132102 32 10 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6096,3048,6031,62,4329770,95531667480862⟩,
    ⟨4876,2633,4858,50,4431700,46563044787028⟩,
    ⟨4876,2633,4859,49,4533631,47185677585403⟩,
    ⟨4876,2633,4888,49,4635561,47887307326619⟩,
    ⟨4876,2828,4914,49,4737492,56529372122273⟩,
    ⟨4876,2828,4942,49,4839422,57334640743371⟩,
    ⟨4876,2828,4941,48,4941352,58090935280178⟩,
    ⟨4267,2475,4318,41,5043282,34477695071335⟩,
    ⟨4267,2688,4371,42,5145213,41759621563097⟩,
    ⟨5410,3408,5566,53,5247143,109626149285871⟩,
    ⟨4876,3072,5020,47,5349073,73241424866797⟩,
    ⟨2971,1872,3054,28,5451003,10166021573060⟩,
    ⟨2971,1872,3071,28,5552934,10307024852019⟩,
    ⟨4267,2688,4427,40,5654864,44574964075519⟩,
    ⟨2971,1872,3070,27,5756794,10563449227237⟩,
    ⟨2971,1872,3086,27,5858724,10700118368935⟩,
    ⟨5410,3787,5711,51,5960655,150777712045235⟩,
    ⟨3581,2507,3773,33,6062585,29181469410829⟩,
    ⟨4267,2987,4508,39,6164515,59665308490259⟩,
    ⟨4267,2987,4530,39,6266445,60378043864220⟩,
    ⟨4876,3413,5182,44,6368376,104288448772171⟩,
    ⟨4876,3413,5170,43,6470306,105473602299410⟩,
    ⟨5410,3787,5775,48,6572236,161910834626454⟩,
    ⟨4267,2987,4544,37,6674166,63229729326686⟩,
    ⟨4267,2987,4566,37,6776097,63976560055970⟩,
    ⟨4876,3413,5231,42,6878027,110433979425634⟩,
    ⟨5410,3787,5807,46,6979957,169387965380879⟩,
    ⟨4876,3608,5280,42,7081887,127537115311507⟩,
    ⟨5410,4003,5861,46,7183818,195568281394024⟩,
    ⟨5410,4003,5887,46,7285748,197646911962370⟩,
    ⟨4876,3608,5311,41,7387678,131722801229697⟩,
    ⟨5410,4003,5898,45,7489608,201888989724238⟩]) (by decide +kernel)
theorem box14_9 : Contact.GridCertificate 132102 9 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6114,2323,4961,54,1280091,44100956810755⟩,
    ⟨7260,2759,5889,64,1371103,87725673681218⟩,
    ⟨6649,2527,5418,58,1462115,62554156795253⟩,
    ⟨7260,2759,5942,63,1553126,90018179232259⟩,
    ⟨6649,2527,5462,57,1644138,64085529814502⟩,
    ⟨6649,2527,5491,57,1735150,64934603929495⟩,
    ⟨6114,2323,5071,52,1826162,46980786221691⟩,
    ⟨6649,2527,5536,56,1917173,66566867249839⟩,
    ⟨6114,2323,5110,51,2008185,48128857082948⟩,
    ⟨5426,2062,4555,45,2099197,30224597423602⟩,
    ⟨4891,1859,4118,40,2190209,20176393899706⟩,
    ⟨4891,1859,4139,40,2281220,20431185476686⟩,
    ⟨6649,2527,5649,54,2372232,70719637828972⟩,
    ⟨6114,2323,5210,49,2463243,51102931130582⟩,
    ⟨4280,1626,3660,34,2554255,12384208190461⟩,
    ⟨6114,2446,5290,51,2645266,57599319143883⟩,
    ⟨4280,1712,3710,35,2736278,13957184979805⟩,
    ⟨4280,1712,3728,35,2827290,14124598754087⟩,
    ⟨5426,2170,4742,44,2918302,36948164152318⟩,
    ⟨4891,1956,4283,39,3009313,24652208660522⟩,
    ⟨4280,1712,3764,34,3100325,14619743978234⟩,
    ⟨4280,1798,3799,35,3191336,16241261892785⟩,
    ⟨4280,1798,3817,35,3282348,16430746860393⟩,
    ⟨4280,1798,3835,35,3373359,16621223094992⟩,
    ⟨3592,1580,3246,30,3464371,9105964874102⟩,
    ⟨3592,1580,3262,30,3555383,9216196294214⟩,
    ⟨4280,1883,3888,35,3646395,18806982522305⟩,
    ⟨4280,1969,3927,36,3737406,20766046156993⟩,
    ⟨3592,1652,3307,30,3828418,10399335122120⟩,
    ⟨4891,2250,4527,41,3919429,36275340945959⟩,
    ⟨5426,2496,5034,45,4010441,55588200282860⟩,
    ⟨4891,2348,4568,41,4101452,40357499003598⟩]) (by decide +kernel)
theorem box13_5 : Contact.GridCertificate 132102 5 13 46849000000000000 :=
  tight_grid_sound (xs:=[
    ⟨3672,1432,2980,36,1297908,5527744333132⟩,
    ⟨3672,1432,3008,35,1457235,5693029603806⟩,
    ⟨3672,1432,3040,35,1616562,5844742861166⟩,
    ⟨3672,1432,3058,34,1775889,5974814482476⟩,
    ⟨2375,902,1986,21,1935216,1016821959521⟩,
    ⟨3672,1432,3096,33,2014880,6213576013049⟩,
    ⟨3672,1432,3111,33,2094543,6288289069009⟩,
    ⟨3672,1432,3126,33,2174207,6363438255734⟩,
    ⟨3672,1432,3127,32,2253870,6431894968553⟩,
    ⟨3672,1432,3142,32,2333534,6508223848159⟩,
    ⟨3672,1432,3156,32,2413197,6579966584418⟩,
    ⟨3672,1432,3171,32,2492861,6657251565458⟩,
    ⟨3633,1453,3156,32,2572524,6759139592810⟩,
    ⟨3633,1453,3171,32,2652188,6838245910810⟩,
    ⟨2906,1162,2538,25,2731851,2821198786571⟩,
    ⟨3557,1494,3143,32,2811515,7046186120578⟩,
    ⟨3380,1420,2993,30,2891178,5806313806815⟩,
    ⟨3380,1420,3007,30,2970842,5873227117925⟩,
    ⟨3557,1494,3168,31,3050505,7278018301122⟩,
    ⟨3557,1494,3182,31,3130169,7357279237506⟩,
    ⟨3557,1494,3176,30,3209832,7425516088234⟩]) (by decide +kernel)
theorem box15_22 : Contact.GridCertificate 132102 22 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6855,2673,5990,51,3137349,96832739044391⟩,
    ⟨6855,2673,6028,50,3368058,99066563728001⟩,
    ⟨6855,2673,6039,49,3483413,100296800172443⟩,
    ⟨6582,2764,5890,50,3598768,99726000386676⟩,
    ⟨6582,2764,5923,50,3714123,101109281857654⟩,
    ⟨6582,2764,5931,49,3829477,102319086718762⟩,
    ⟨6582,2764,5963,49,3944832,103681273280490⟩,
    ⟨6582,2764,5970,48,4060187,104937733309249⟩,
    ⟨6582,2764,6002,48,4175542,106325642531649⟩,
    ⟨6582,2764,6007,47,4290896,107577273363962⟩,
    ⟨6251,2875,5818,48,4406251,106310492510758⟩,
    ⟨6251,2875,5822,47,4521605,107605723085926⟩,
    ⟨6251,2875,5853,47,4636960,109017694699752⟩,
    ⟨6251,2875,5855,46,4752314,110318984338648⟩,
    ⟨6251,2875,5906,46,4983024,112691507195027⟩,
    ⟨5951,2976,5712,45,5213733,112391754449869⟩,
    ⟨5552,3109,5444,44,5444442,109983890116930⟩,
    ⟨5552,3109,5468,43,5675151,112704955791644⟩,
    ⟨5148,3243,5232,42,6136570,110772941800704⟩,
    ⟨5148,3243,5264,40,6597988,115964343589915⟩]) (by decide +kernel)
theorem box16_10 : Contact.GridCertificate 132102 10 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6583,2567,5491,51,2150006,75768702101699⟩,
    ⟨6583,2567,5572,49,2564409,79406629545363⟩,
    ⟨6583,2567,5619,48,2771611,81578900586147⟩,
    ⟨6583,2567,5656,47,2978812,83477624437443⟩,
    ⟨6583,2567,5712,47,3186014,85527951467301⟩,
    ⟨6583,2567,5745,46,3393215,87399753064719⟩,
    ⟨6363,2672,5633,46,3600417,89765393556852⟩,
    ⟨6363,2672,5688,46,3807618,91933478502507⟩,
    ⟨6363,2672,5717,45,4014820,93949580893202⟩,
    ⟨6363,2672,5745,44,4222021,96020047709927⟩,
    ⟨6092,2802,5621,45,4429223,98664949855374⟩,
    ⟨6092,2802,5646,44,4636424,100838634143220⟩]) (by decide +kernel)
theorem box13_34 : Contact.GridCertificate 132102 34 13 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨5426,2496,5164,44,4613615,58002733790825⟩,
    ⟨5711,2627,5458,46,4735151,72208272617030⟩,
    ⟨5711,2627,5484,45,4978223,73944351267916⟩,
    ⟨5354,2677,5251,44,5221295,69891084565002⟩,
    ⟨5354,2677,5278,43,5464367,71735844100524⟩,
    ⟨4897,2742,4942,40,5950511,66778525497801⟩,
    ⟨4453,2805,4573,36,6436654,61496979180546⟩,
    ⟨4107,2854,4372,33,7408941,60053134575425⟩,
    ⟨4107,2854,4404,30,8381228,65361858710796⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitElevate3

section UnitElevate4
noncomputable section
namespace Pine71.Biv
theorem box14_19 : Contact.GridCertificate 132102 19 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6106,2320,5241,48,2615730,52100908443044⟩,
    ⟨6640,2523,5724,52,2721180,73771049229772⟩,
    ⟨6106,2442,5328,50,2826631,58884775858044⟩,
    ⟨6640,2656,5817,54,2932081,83431610872352⟩,
    ⟨6106,2442,5365,49,3037532,60349830316334⟩,
    ⟨6640,2656,5860,53,3142982,85558910821338⟩,
    ⟨6640,2656,5859,52,3195708,86166815162042⟩,
    ⟨6640,2656,5874,52,3248433,86711633914593⟩,
    ⟨6640,2656,5890,52,3301158,87294634469109⟩,
    ⟨6640,2656,5906,52,3353883,87879549232553⟩,
    ⟨6106,2565,5467,49,3406609,69491508961324⟩,
    ⟨6106,2565,5481,49,3459334,69930952620706⟩,
    ⟨6106,2565,5496,49,3512059,70403844750267⟩,
    ⟨6640,2789,5987,53,3564784,99136211937123⟩,
    ⟨5419,2276,4893,43,3617510,44181738353391⟩,
    ⟨6106,2565,5518,48,3670235,71747743902204⟩,
    ⟨6640,2789,6012,52,3722960,101006442769158⟩,
    ⟨4885,2052,4429,38,3775685,29717650363114⟩,
    ⟨4885,2052,4447,38,3881136,30015324429568⟩,
    ⟨5419,2384,4976,43,3986586,50465501258158⟩,
    ⟨5419,2384,5002,43,4092036,51116861193576⟩,
    ⟨2976,1309,2746,23,4197486,4673799254244⟩,
    ⟨4885,2247,4560,39,4302937,37795522853167⟩,
    ⟨4274,1966,4007,34,4408387,22397926793620⟩,
    ⟨3587,1722,3392,29,4513838,12246647763017⟩,
    ⟨4274,2137,4073,35,4619288,27185889418427⟩,
    ⟨2976,1488,2841,24,4724739,6443388669311⟩,
    ⟨4177,2256,4042,35,4830189,29737521742975⟩,
    ⟨4177,2256,4063,35,4935639,30115568864439⟩,
    ⟨4570,2651,4487,39,5041089,50576633693946⟩,
    ⟨3998,2319,3943,34,5146540,29967989564413⟩,
    ⟨5070,2941,5022,43,5251990,78646989568043⟩,
    ⟨4337,2732,4355,38,5357441,50423823963350⟩,
    ⟨4812,3032,4852,42,5462891,77483978254489⟩,
    ⟨4812,3032,4845,41,5568342,78403922397179⟩,
    ⟨4337,2732,4391,37,5673792,52305089504193⟩,
    ⟨5779,4623,5745,45,5884692,274292005970280⟩]) (by decide +kernel)
theorem box13_9 : Contact.GridCertificate 132102 9 13 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨7260,2759,5916,68,1359958,82677074097063⟩,
    ⟨6649,2527,5476,62,1530836,59777603449907⟩,
    ⟨6649,2527,5517,61,1701714,61137554875731⟩,
    ⟨6649,2527,5561,60,1872592,62626907943988⟩,
    ⟨6114,2323,5164,55,2043470,45876458290093⟩,
    ⟨6114,2323,5181,54,2128909,46496669655649⟩,
    ⟨6649,2527,5652,58,2214348,65845176080919⟩,
    ⟨6649,2527,5680,58,2299787,66652104520037⟩,
    ⟨6649,2527,5693,57,2385226,67409036242705⟩,
    ⟨6114,2446,5288,55,2427946,53444042255221⟩,
    ⟨6649,2660,5753,59,2470665,75215709169259⟩,
    ⟨6114,2446,5300,54,2513385,54094061209645⟩,
    ⟨6114,2446,5313,54,2556104,54422158025452⟩,
    ⟨6114,2446,5326,54,2598824,54751228376400⟩,
    ⟨6114,2446,5339,54,2641543,55081249294101⟩,
    ⟨6649,2660,5809,58,2684263,77518593695048⟩,
    ⟨6649,2660,5823,58,2726982,77978386608445⟩,
    ⟨6649,2660,5837,58,2769702,78439465122580⟩,
    ⟨6649,2660,5851,58,2812421,78901997453563⟩,
    ⟨6649,2660,5848,57,2855141,79334044001619⟩,
    ⟨6649,2660,5862,57,2897860,79800954719626⟩,
    ⟨4280,1798,3804,38,2940580,15094194189499⟩,
    ⟨6649,2793,5923,59,2983299,88650143835335⟩,
    ⟨6114,2568,5455,54,3026019,63710275898618⟩,
    ⟨6114,2568,5468,54,3068738,64083502711451⟩,
    ⟨4891,2054,4382,43,3111458,26366855522373⟩,
    ⟨6649,2793,5961,58,3154177,90705667155912⟩,
    ⟨6114,2568,5488,53,3196897,65176226559369⟩,
    ⟨6114,2690,5538,55,3239616,71762607645677⟩,
    ⟨3592,1580,3260,32,3325055,8591622914674⟩,
    ⟨4891,2152,4448,43,3410494,29951694670016⟩,
    ⟨4280,1969,3938,39,3495933,19380068376341⟩,
    ⟨3592,1652,3306,32,3581372,9706036075801⟩,
    ⟨4891,2250,4531,44,3666811,33845094107383⟩,
    ⟨4280,2054,3994,39,3752250,21810645739945⟩,
    ⟨2980,1430,2798,27,3923128,5198532094919⟩]) (by decide +kernel)
theorem box14_15 : Contact.GridCertificate 132102 15 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6644,2525,5581,55,2081474,68172141861007⟩,
    ⟨6109,2321,5152,50,2181149,49326010708939⟩,
    ⟨6109,2321,5180,50,2280824,49991100979056⟩,
    ⟨6644,2525,5655,54,2380499,70815672564990⟩,
    ⟨6109,2321,5215,49,2480174,51150408616392⟩,
    ⟨6644,2525,5696,53,2579849,72517941708271⟩,
    ⟨6644,2525,5726,53,2679524,73461785375003⟩,
    ⟨6109,2444,5310,50,2779199,58474146599568⟩,
    ⟨6644,2658,5799,54,2878874,82898181873263⟩,
    ⟨6644,2658,5829,54,2978549,83958531027730⟩,
    ⟨6644,2658,5840,53,3078224,84948053078450⟩,
    ⟨6644,2658,5870,53,3177899,86024367653231⟩,
    ⟨6109,2444,5410,48,3277574,62186402298955⟩,
    ⟨6109,2566,5467,50,3327412,68935403861549⟩,
    ⟨6644,2790,5953,54,3377249,97019021614143⟩,
    ⟨6109,2566,5483,49,3476924,70031453764950⟩,
    ⟨4887,2053,4404,39,3576598,28993867825724⟩,
    ⟨4276,1881,3890,35,3676273,18799880943125⟩,
    ⟨3589,1579,3274,29,3775948,9435802587250⟩,
    ⟨5422,2386,4974,44,3875623,49937914692984⟩,
    ⟨4276,1881,3926,34,3975298,19491121173133⟩,
    ⟨4276,1967,3969,35,4074973,21578116301106⟩,
    ⟨3589,1651,3339,29,4174648,10819362273295⟩,
    ⟨4276,2052,4007,35,4274323,24041792139483⟩,
    ⟨4276,2052,4027,35,4373997,24337161345787⟩,
    ⟨4276,2138,4072,36,4473672,26762385745103⟩,
    ⟨4276,2309,4117,37,4573347,31627011121707⟩,
    ⟨4887,2639,4722,42,4673022,54707814104270⟩,
    ⟨3582,2078,3512,32,4772697,18435021322603⟩,
    ⟨4878,2829,4789,43,4872372,64268315780100⟩,
    ⟨4878,2829,4814,43,4972047,65082922074523⟩,
    ⟨4640,2923,4633,42,5071722,63735120754175⟩,
    ⟨4640,2923,4657,42,5171396,64531121262575⟩]) (by decide +kernel)
theorem box13_7 : Contact.GridCertificate 132102 7 13 52734000000000000 :=
  tight_grid_sound (xs:=[
    ⟨3993,1557,3245,39,1255045,7764359267462⟩,
    ⟨3993,1557,3296,38,1585250,8118307901092⟩,
    ⟨3993,1557,3322,37,1750353,8334911762651⟩,
    ⟨4039,1535,3378,36,1915455,8535867506264⟩,
    ⟨3993,1557,3365,36,1998007,8672501730652⟩,
    ⟨3993,1557,3382,36,2080558,8781281628322⟩,
    ⟨3993,1557,3399,36,2163109,8890833947212⟩,
    ⟨3993,1557,3401,35,2245660,8984461156019⟩,
    ⟨3993,1557,3418,35,2328212,9095560743655⟩,
    ⟨3993,1557,3434,35,2410763,9200730883305⟩,
    ⟨3993,1557,3447,35,2452039,9286610566716⟩,
    ⟨3993,1557,3455,35,2493314,9339649419429⟩,
    ⟨3752,1501,3259,33,2575865,7697507115813⟩,
    ⟨3993,1557,3463,34,2617141,9488949665437⟩,
    ⟨3993,1557,3471,34,2658417,9542882362830⟩,
    ⟨3863,1622,3399,35,2699693,9675703030041⟩,
    ⟨3863,1622,3407,35,2740968,9731753978132⟩,
    ⟨3863,1622,3415,35,2782244,9787952946059⟩,
    ⟨3863,1622,3424,35,2823519,9851352647682⟩,
    ⟨3863,1622,3432,35,2864795,9907863299529⟩,
    ⟨3863,1622,3422,34,2906070,9952675759038⟩,
    ⟨3863,1622,3430,34,2947346,10009959860053⟩,
    ⟨3863,1622,3438,34,2988622,10067392294360⟩,
    ⟨3863,1622,3450,34,3071173,10153817114593⟩,
    ⟨3670,1541,3287,32,3153724,8358934422191⟩,
    ⟨3863,1622,3463,33,3236275,10379123617297⟩,
    ⟨3863,1622,3478,33,3318827,10489745004960⟩,
    ⟨3703,1703,3395,34,3401378,10704600998701⟩,
    ⟨3703,1703,3411,34,3483929,10828298493343⟩,
    ⟨3703,1703,3405,33,3566480,10935604788747⟩]) (by decide +kernel)
theorem box13_6 : Contact.GridCertificate 132102 6 13 52734000000000000 :=
  tight_grid_sound (xs:=[
    ⟨4063,1585,3344,40,1441579,8583175963646⟩,
    ⟨4063,1585,3352,38,1603794,8736235582361⟩,
    ⟨4063,1585,3387,38,1766009,8964310416770⟩,
    ⟨3574,1358,2993,32,1928224,5237359465938⟩,
    ⟨4063,1585,3431,37,2009331,9324650452524⟩,
    ⟨4063,1585,3434,36,2090438,9423816793175⟩,
    ⟨4063,1585,3451,36,2171546,9539624536502⟩,
    ⟨4063,1585,3468,36,2252653,9656126224786⟩,
    ⟨4063,1585,3485,36,2333761,9773315636942⟩,
    ⟨4063,1585,3486,35,2414868,9874090516306⟩,
    ⟨4063,1585,3502,35,2495976,9985909958280⟩,
    ⟨4063,1585,3519,35,2577083,10105376421975⟩,
    ⟨4063,1585,3531,35,2617637,10190299028101⟩,
    ⟨4063,1585,3539,35,2658190,10247168319057⟩,
    ⟨3934,1652,3467,36,2698744,10411039491907⟩,
    ⟨3934,1652,3475,36,2739297,10470215803963⟩,
    ⟨3934,1652,3466,35,2779851,10519103840906⟩,
    ⟨3934,1652,3474,35,2820405,10578824249201⟩,
    ⟨3934,1652,3487,35,2901512,10676195315683⟩,
    ⟨3934,1652,3503,35,2982620,10796810831368⟩,
    ⟨3934,1652,3519,35,3063727,10918373146936⟩,
    ⟨3934,1652,3516,34,3144835,11028713605650⟩,
    ⟨3934,1652,3532,34,3225942,11152018936488⟩,
    ⟨3772,1735,3447,35,3307049,11380726462142⟩,
    ⟨3772,1735,3463,35,3388156,11510690597262⟩]) (by decide +kernel)
theorem box15_23 : Contact.GridCertificate 132102 23 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6585,2568,5829,48,3505954,85762694699207⟩,
    ⟨6315,2652,5660,48,3622753,84802811484070⟩,
    ⟨6315,2652,5667,47,3739551,85824391019412⟩,
    ⟨6315,2652,5698,47,3856350,86984832893845⟩,
    ⟨6315,2652,5729,47,3973148,88152845853654⟩,
    ⟨6315,2652,5735,46,4089947,89227268895697⟩,
    ⟨6315,2652,5765,46,4206745,90378811655555⟩,
    ⟨6315,2652,5769,45,4323544,91449578417156⟩,
    ⟨5986,2754,5554,45,4440342,89690541090827⟩,
    ⟨5986,2754,5584,45,4557141,90885872418430⟩,
    ⟨5986,2754,5614,45,4673939,92089231814222⟩,
    ⟨5986,2754,5635,44,4907536,94013400764895⟩,
    ⟨5690,2845,5443,43,5141133,93136840409900⟩,
    ⟨5690,2845,5468,42,5374730,95446701865075⟩,
    ⟨5299,2967,5202,41,5608327,92817165912443⟩,
    ⟨5299,2967,5222,40,5841924,95106747762316⟩,
    ⟨4905,3090,4986,39,6309118,92856420500806⟩,
    ⟨4587,3188,4778,37,6776312,91266969582558⟩]) (by decide +kernel)
theorem box16_8 : Contact.GridCertificate 132102 8 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6767,2639,5592,54,1862664,82137214205715⟩,
    ⟨6767,2639,5669,52,2265516,85705852263029⟩,
    ⟨6767,2639,5701,50,2466942,87855699700565⟩,
    ⟨6767,2639,5758,50,2668368,90043482537520⟩,
    ⟨6767,2639,5796,49,2869794,92090776502830⟩,
    ⟨6767,2639,5832,48,3071220,94155682403244⟩,
    ⟨6767,2639,5867,47,3272646,96267890032883⟩,
    ⟨6767,2639,5921,47,3474072,98460338317911⟩,
    ⟨6548,2750,5832,48,3675498,101637287268281⟩,
    ⟨6548,2750,5864,47,3876924,103898696383767⟩,
    ⟨6548,2750,5893,46,4078350,106129621415524⟩,
    ⟨6277,2887,5768,47,4279776,109384145388109⟩]) (by decide +kernel)
theorem box12_34 : Contact.GridCertificate 132102 34 12 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6347,3047,6129,55,4608043,114684272926554⟩,
    ⟨5813,2790,5635,50,4724006,81726599575030⟩,
    ⟨5628,2814,5502,49,4839970,79319977606080⟩,
    ⟨5902,3305,5846,53,4955933,123495930628779⟩,
    ⟨5902,3305,5969,53,5419786,130056552891084⟩,
    ⟨5356,3374,5495,47,5883639,118934660601095⟩,
    ⟨5356,3374,5542,45,6347492,125058369547725⟩,
    ⟨4931,3427,5279,41,7275198,121303435678276⟩,
    ⟨4931,3427,5349,38,8202904,132215286346097⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitElevate4
end

section
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000

section UnitElevate5
noncomputable section
namespace Pine71.Biv
theorem box13_10 : Contact.GridCertificate 132102 10 13 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨7259,2758,5958,67,1494965,84392972309870⟩,
    ⟨6648,2526,5509,61,1668731,60877961017349⟩,
    ⟨6648,2526,5552,60,1842497,62334651506442⟩,
    ⟨6113,2323,5157,55,2016263,45724446971282⟩,
    ⟨6113,2323,5173,54,2103146,46320765867117⟩,
    ⟨6648,2526,5644,58,2190029,65570498265287⟩,
    ⟨6648,2526,5673,58,2276912,66403730913502⟩,
    ⟨6648,2526,5686,57,2363795,67156700331160⟩,
    ⟨6648,2526,5704,57,2407237,67682067568598⟩,
    ⟨6648,2526,5719,57,2450678,68121421376786⟩,
    ⟨6113,2445,5293,54,2494120,53879762122475⟩,
    ⟨6113,2445,5306,54,2537561,54206182427359⟩,
    ⟨6113,2445,5320,54,2581003,54559299250081⟩,
    ⟨6113,2445,5333,54,2624444,54888785293672⟩,
    ⟨6648,2659,5802,58,2667885,77237900425987⟩,
    ⟨6648,2659,5817,58,2711326,77729801243367⟩,
    ⟨6648,2659,5831,58,2754768,78190253195780⟩,
    ⟨5425,2170,4765,47,2798209,34854785790074⟩,
    ⟨6648,2659,5843,57,2841651,79114520223730⟩,
    ⟨6648,2659,5857,57,2885092,79580483947927⟩,
    ⟨6648,2659,5871,57,2928534,80047767656901⟩,
    ⟨6648,2792,5918,59,2971975,88410932966520⟩,
    ⟨6113,2567,5451,54,3015417,63552193159929⟩,
    ⟨4890,2054,4368,43,3058858,26162583740936⟩,
    ⟨6113,2567,5478,54,3102300,64327782057916⟩,
    ⟨6648,2792,5958,58,3145741,90536243569766⟩,
    ⟨6648,2792,5972,58,3189183,91059512899586⟩,
    ⟨6113,2567,5498,53,3232624,65422417862813⟩,
    ⟨6113,2690,5549,55,3276066,72119555076294⟩,
    ⟨6113,2690,5562,55,3319507,72533888306719⟩,
    ⟨4890,2152,4446,43,3406389,29921155958480⟩,
    ⟨2980,1311,2719,26,3493272,4156197883157⟩,
    ⟨4279,1883,3915,37,3580155,17936167686576⟩,
    ⟨3591,1652,3321,32,3667038,9815439520754⟩,
    ⟨4279,2054,3993,39,3753921,21800751025642⟩,
    ⟨2980,1371,2776,26,3927687,4778623976013⟩,
    ⟨2980,1490,2824,27,4101452,5774220476183⟩]) (by decide +kernel)
theorem box14_17 : Contact.GridCertificate 132102 17 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6108,2321,5184,49,2348602,50405295036924⟩,
    ⟨6108,2321,5212,49,2451165,51080670679663⟩,
    ⟨6642,2524,5691,53,2553728,72312726396422⟩,
    ⟨5420,2060,4664,43,2656290,32442352259245⟩,
    ⟨6108,2443,5305,50,2758853,58297941223804⟩,
    ⟨6108,2443,5335,50,2861416,59116131963839⟩,
    ⟨6642,2657,5825,54,2963979,83765778622706⟩,
    ⟨6642,2657,5836,53,3066541,84751828495483⟩,
    ⟨6642,2657,5867,53,3169104,85863358771181⟩,
    ⟨6108,2443,5399,48,3220386,61833263240689⟩,
    ⟨6108,2443,5413,48,3271667,62227887072745⟩,
    ⟨6642,2790,5935,54,3322949,96309904263954⟩,
    ⟨6642,2790,5951,54,3374230,96951025442730⟩,
    ⟨6108,2565,5473,49,3425511,69671869203521⟩,
    ⟨6108,2565,5488,49,3476792,70143445181792⟩,
    ⟨6108,2565,5502,49,3528074,70584938250451⟩,
    ⟨6642,2790,5992,53,3579355,99396945722709⟩,
    ⟨5420,2276,4905,43,3681917,44442103748338⟩,
    ⟨2977,1250,2694,23,3784480,4067305764958⟩,
    ⟨4275,1881,3908,34,3887042,19275967524084⟩,
    ⟨4275,1881,3928,34,3989605,19518873562299⟩,
    ⟨4275,1966,3971,35,4092168,21587779912400⟩,
    ⟨3588,1650,3341,29,4194731,10824714770320⟩,
    ⟨4275,1966,3986,34,4297293,22106466750858⟩,
    ⟨4275,2052,4031,35,4399856,24403365652134⟩,
    ⟨3588,1722,3391,29,4502418,12234112305103⟩,
    ⟨5420,2710,5178,45,4604981,70325204778484⟩,
    ⟨4886,2638,4729,42,4707543,54898094730741⟩,
    ⟨4275,2308,4138,36,4810106,32518405552844⟩,
    ⟨4129,2395,4051,36,4912669,33144447251418⟩,
    ⟨4129,2395,4072,36,5015232,33564262264140⟩,
    ⟨5899,3421,5834,51,5117794,141884107710289⟩,
    ⟨4974,3134,4973,44,5220357,85846908224760⟩,
    ⟨4974,3134,4999,44,5322919,86932768114550⟩,
    ⟨4483,2824,4508,39,5425482,57962475004668⟩,
    ⟨4483,2824,4531,39,5528044,58677258980617⟩]) (by decide +kernel)
theorem box10_33 : Contact.GridCertificate 132102 33 10 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨4876,2633,4891,50,4463334,47374542595472⟩,
    ⟨6095,3291,6081,61,4566708,116023295788326⟩,
    ⟨6095,3291,6117,61,4670082,117746392497322⟩,
    ⟨6095,3535,6149,61,4773456,139016962977720⟩,
    ⟨6095,3535,6156,60,4876831,140948310579076⟩,
    ⟨6095,3535,6192,60,4980205,143010337206497⟩,
    ⟨4266,2474,4327,41,5083579,34644896688772⟩,
    ⟨4876,3072,5007,48,5186953,71781556725495⟩,
    ⟨4876,3072,5004,47,5290328,72716400821770⟩,
    ⟨5409,3408,5578,52,5393702,111754806300252⟩,
    ⟨2971,1872,3062,28,5497076,10239819803963⟩,
    ⟨3580,2255,3685,33,5600450,21888565299250⟩,
    ⟨3580,2255,3705,33,5703824,22184568999833⟩,
    ⟨2971,1872,3078,27,5807198,10639180399192⟩,
    ⟨2971,1872,3094,27,5910572,10776430537986⟩,
    ⟨3580,2255,3729,32,6013946,23036509227157⟩,
    ⟨4266,2986,4496,39,6117321,59300609620014⟩,
    ⟨4266,2986,4519,39,6220695,60040975919106⟩,
    ⟨3580,2506,3785,32,6324069,30074933591907⟩,
    ⟨4266,2986,4528,38,6427443,61486348488662⟩,
    ⟨4876,3413,5185,43,6530817,106324973032266⟩,
    ⟨5409,3786,5753,47,6634191,163004259172120⟩,
    ⟨4266,2986,4557,37,6737565,63683704719950⟩,
    ⟨4876,3413,5222,42,6840939,110085775251593⟩,
    ⟨5409,3786,5797,46,6944314,168743080967789⟩,
    ⟨4876,3413,5231,41,7047688,112551639611159⟩,
    ⟨5245,3881,5690,45,7151062,172338959647396⟩,
    ⟨4728,3499,5130,40,7254436,114974876131776⟩,
    ⟨5245,3881,5701,44,7357810,176110178589281⟩,
    ⟨4728,3499,5134,39,7461184,117427610691288⟩,
    ⟨5245,3881,5709,43,7564558,179820636092089⟩,
    ⟨5245,3881,5735,43,7667932,181789767485197⟩]) (by decide +kernel)
theorem box14_13 : Contact.GridCertificate 132102 13 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6645,2525,5516,56,1814347,65885490120512⟩,
    ⟨6645,2525,5539,56,1911134,66569781959828⟩,
    ⟨6111,2322,5116,51,2007921,48238067103652⟩,
    ⟨6645,2525,5583,55,2104708,68228672326917⟩,
    ⟨6111,2322,5152,50,2201496,49361271371735⟩,
    ⟨6111,2322,5180,50,2298283,50027438596985⟩,
    ⟨6645,2525,5656,54,2395070,70841939662700⟩,
    ⟨6111,2322,5217,49,2491857,51236870762926⟩,
    ⟨6645,2525,5698,53,2588645,72576004160579⟩,
    ⟨6645,2658,5756,55,2685432,80844300440233⟩,
    ⟨4888,1955,4248,40,2782219,23911862582891⟩,
    ⟨6645,2658,5798,54,2879006,82855286113841⟩,
    ⟨6645,2658,5828,54,2975793,83914371729213⟩,
    ⟨4888,1955,4295,39,3072580,24802052570669⟩,
    ⟨6645,2658,5868,53,3169367,85945268414403⟩,
    ⟨6111,2567,5445,50,3266154,68297499092624⟩,
    ⟨2979,1251,2661,24,3362942,3879486005678⟩,
    ⟨3590,1508,3224,29,3459729,8303114806178⟩,
    ⟨4888,2053,4400,39,3556516,28925764725155⟩,
    ⟨4277,1882,3887,35,3653303,18780920176255⟩,
    ⟨4277,1882,3906,35,3750090,19007425557588⟩,
    ⟨5423,2386,4968,44,3846877,49780947690371⟩,
    ⟨4277,1882,3921,34,3943664,19447624511437⟩,
    ⟨4277,1967,3963,35,4040451,21493458928874⟩,
    ⟨3590,1651,3333,29,4137239,10769426678532⟩,
    ⟨4888,2346,4596,41,4234026,40919223736542⟩,
    ⟨2979,1490,2815,25,4330813,6172748028995⟩,
    ⟨5423,2712,5161,46,4427600,68986381421353⟩,
    ⟨4888,2640,4714,43,4524387,53769267158575⟩,
    ⟨4888,2640,4737,43,4621174,54407078563648⟩,
    ⟨4888,2835,4787,44,4717961,63568026038824⟩,
    ⟨4888,2835,4811,44,4814748,64342643530609⟩]) (by decide +kernel)
theorem box15_19 : Contact.GridCertificate 132102 19 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6920,2906,6067,56,2954372,113034087256547⟩,
    ⟨6920,2906,6081,55,3065395,114437321198748⟩,
    ⟨6746,2698,5913,51,3176418,95418055707505⟩,
    ⟨6178,2471,5429,46,3287441,67905028513522⟩,
    ⟨6746,2698,5954,50,3398464,97794198259505⟩,
    ⟨3977,1591,3518,29,3509487,11910924851091⟩,
    ⟨4913,2063,4392,37,3620510,30916745886640⟩,
    ⟨6021,2529,5403,45,3731533,70775866335814⟩,
    ⟨5536,2325,4985,41,3842556,51171610720495⟩,
    ⟨4913,2063,4438,36,3953579,32097733197920⟩,
    ⟨6585,3029,6065,52,4064602,125911763554146⟩,
    ⟨6585,3029,6073,51,4175625,127494814144449⟩,
    ⟨6585,3029,6105,51,4286648,129155376539661⟩,
    ⟨6585,3029,6111,50,4397671,130738729662560⟩,
    ⟨6585,3029,6143,50,4508694,132426755432052⟩,
    ⟨6585,3029,6167,49,4730740,135071900833626⟩,
    ⟨6281,3140,6003,49,4952786,135562125097554⟩,
    ⟨6281,3140,6034,48,5174832,138834414983944⟩,
    ⟨5874,3289,5761,47,5396878,136987457741091⟩,
    ⟨5461,3440,5483,46,5618924,133336821005874⟩,
    ⟨5461,3440,5547,45,6063016,138994996245862⟩]) (by decide +kernel)
theorem box11_33 : Contact.GridCertificate 132102 33 11 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6095,3048,5997,58,4468906,101727057226326⟩,
    ⟨6095,3048,5984,57,4577853,102233598944575⟩,
    ⟨6095,3048,5990,56,4686800,103587793287020⟩,
    ⟨5409,2921,5380,51,4795747,76614642899077⟩,
    ⟨5409,2921,5382,50,4904694,77646281692021⟩,
    ⟨5809,3369,5850,55,5013641,122033756128131⟩,
    ⟨4647,2695,4676,43,5122588,50537626987825⟩,
    ⟨5809,3369,5856,53,5231534,125342269924531⟩,
    ⟨5156,2990,5225,47,5340481,78773687448912⟩,
    ⟨4810,3030,4905,44,5449428,72125653829088⟩,
    ⟨4336,2732,4424,39,5558375,48222046834278⟩,
    ⟨3794,2390,3888,34,5667321,28594389885706⟩,
    ⟨3184,2006,3263,28,5776268,14343328310241⟩,
    ⟨3184,2006,3280,28,5885215,14528290253483⟩,
    ⟨5515,4412,5856,52,6103108,226174385900623⟩,
    ⟨5515,4412,5932,51,6538895,236436829778402⟩,
    ⟨5515,4412,5977,49,6974682,247709091768811⟩,
    ⟨5515,4412,6012,45,7846256,267486442186199⟩]) (by decide +kernel)
theorem box11_34 : Contact.GridCertificate 132102 34 11 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6094,3047,6011,57,4602470,103335178667299⟩,
    ⟨6094,3047,5999,56,4712861,103926620703187⟩,
    ⟨5978,3228,5946,56,4823252,114873879002087⟩,
    ⟨5305,2865,5286,49,4933642,72159308610120⟩,
    ⟨6125,3552,6149,57,5044033,151461500698224⟩,
    ⟨5632,3267,5674,52,5154424,109794699717138⟩,
    ⟨4506,2613,4546,41,5264815,45472279930709⟩,
    ⟨4506,2613,4572,41,5375205,46120234488215⟩,
    ⟨5252,3309,5365,48,5485596,103207437131048⟩,
    ⟨4661,2936,4768,42,5595987,64775542454959⟩,
    ⟨5649,4237,5937,54,5816768,209447797360412⟩,
    ⟨5649,4237,5985,52,6258330,219241178243482⟩,
    ⟨5649,4237,6012,47,7141455,238414625066992⟩,
    ⟨5340,4272,5934,45,8024580,240438922627252⟩]) (by decide +kernel)
theorem box12_35 : Contact.GridCertificate 132102 35 12 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6282,3141,6154,55,4859014,123468394031091⟩,
    ⟨6282,3141,6194,54,5093828,126835270671105⟩,
    ⟨5729,3208,5787,50,5563457,117205612922377⟩,
    ⟨5194,3272,5347,45,6033086,107037149374272⟩,
    ⟨5194,3272,5389,43,6502714,112518743788375⟩,
    ⟨4781,3323,5123,39,7441971,108990130144983⟩,
    ⟨4781,3323,5182,36,8381228,118695297002623⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitElevate5

section UnitElevate6
noncomputable section
namespace Pine71.Biv
theorem box13_8 : Contact.GridCertificate 132102 8 13 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨7261,2759,5873,69,1224950,80923913267917⟩,
    ⟨5427,2062,4432,51,1392940,25902905281097⟩,
    ⟨6650,2527,5480,62,1560931,59883583800593⟩,
    ⟨6650,2527,5524,61,1728921,61327637991181⟩,
    ⟨6115,2324,5117,55,1896912,44883657522367⟩,
    ⟨6650,2527,5588,59,1980907,63684949784677⟩,
    ⟨6115,2324,5161,54,2064902,46089337883367⟩,
    ⟨6115,2324,5187,54,2148897,46665052486475⟩,
    ⟨6650,2527,5658,58,2232892,66015268194745⟩,
    ⟨6650,2527,5686,58,2316887,66824005020079⟩,
    ⟨6650,2527,5690,57,2358885,67319991422197⟩,
    ⟨6115,2446,5281,55,2400882,53267022439172⟩,
    ⟨6115,2446,5294,55,2442880,53590471540000⟩,
    ⟨6115,2446,5292,54,2484878,53890799590805⟩,
    ⟨6650,2660,5773,59,2526876,75857594542854⟩,
    ⟨6650,2660,5787,59,2568873,76310896938408⟩,
    ⟨6650,2660,5801,59,2610871,76765481803281⟩,
    ⟨6650,2660,5799,58,2652868,77187510351936⟩,
    ⟨6650,2660,5813,58,2694866,77646161634207⟩,
    ⟨6650,2660,5827,58,2736863,78106092647910⟩,
    ⟨6650,2660,5841,58,2778861,78567296855465⟩,
    ⟨6115,2446,5378,53,2820858,56467622241520⟩,
    ⟨6650,2660,5851,57,2862856,79430331913755⟩,
    ⟨6650,2660,5865,57,2904853,79898559539776⟩,
    ⟨4280,1798,3806,38,2946851,15112758671708⟩,
    ⟨6650,2793,5926,59,2988848,88754813085776⟩,
    ⟨6115,2568,5457,54,3030846,63763371511604⟩,
    ⟨4892,2055,4373,43,3072843,26257132222984⟩,
    ⟨4892,2055,4383,43,3114841,26404432764014⟩,
    ⟨6115,2691,5532,56,3156839,71048006558344⟩,
    ⟨3592,1580,3245,32,3240834,8494090290829⟩,
    ⟨3592,1580,3260,32,3324829,8590855816419⟩,
    ⟨4280,1883,3900,38,3408824,17547795752838⟩,
    ⟨2981,1371,2740,27,3492819,4543572860740⟩,
    ⟨3592,1652,3305,32,3576814,9697719510371⟩,
    ⟨4892,2250,4530,44,3660809,33822445877298⟩,
    ⟨4280,2054,3992,39,3744804,21780208715832⟩]) (by decide +kernel)
theorem box13_11 : Contact.GridCertificate 132102 11 13 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6647,2526,5499,61,1629973,60606259862021⟩,
    ⟨6647,2526,5542,60,1806627,62059038361630⟩,
    ⟨6112,2323,5149,55,1983281,45551400689593⟩,
    ⟨6112,2323,5186,54,2159934,46610387251312⟩,
    ⟨6647,2526,5663,58,2248261,66118156556827⟩,
    ⟨6647,2526,5677,57,2336588,66896912833066⟩,
    ⟨6647,2526,5695,57,2380752,67420728991362⟩,
    ⟨6647,2526,5710,57,2424915,67859372492896⟩,
    ⟨6647,2659,5751,59,2469078,75105502119164⟩,
    ⟨6112,2445,5298,54,2513241,54007831701542⟩,
    ⟨6112,2445,5312,54,2557405,54359976024583⟩,
    ⟨6112,2445,5325,54,2601568,54688201619994⟩,
    ⟨6112,2445,5339,54,2645732,55043630117797⟩,
    ⟨6647,2659,5809,58,2689895,77470958382540⟩,
    ⟨6112,2445,5349,53,2734059,55684393328368⟩,
    ⟨6647,2659,5838,58,2778222,78425143959480⟩,
    ⟨6112,2445,5376,53,2822385,56379216893474⟩,
    ⟨6647,2659,5850,57,2866548,79350980744100⟩,
    ⟨6647,2659,5864,57,2910712,79817817675799⟩,
    ⟨6647,2659,5878,57,2954875,80285950101177⟩,
    ⟨6112,2567,5445,54,2999039,63384564819815⟩,
    ⟨4890,2054,4364,43,3043202,26105752377144⟩,
    ⟨4890,2054,4375,43,3087366,26267610087690⟩,
    ⟨6647,2792,5952,58,3131529,90317892407434⟩,
    ⟨6647,2792,5967,58,3175692,90878296107109⟩,
    ⟨6112,2567,5494,53,3219855,65310175396938⟩,
    ⟨6112,2567,5507,53,3264019,65689632489284⟩,
    ⟨6112,2689,5558,55,3308182,72361875979149⟩,
    ⟨6647,2925,6043,59,3352346,101880218166602⟩,
    ⟨6112,2689,5565,54,3396509,73192478111746⟩,
    ⟨2979,1311,2717,26,3484836,4148977286677⟩,
    ⟨3591,1580,3283,31,3573162,8870913522072⟩,
    ⟨3591,1652,3319,32,3661489,9802100854479⟩,
    ⟨2979,1370,2755,26,3749816,4684236578118⟩,
    ⟨2979,1370,2775,26,3926469,4767892008937⟩,
    ⟨2979,1490,2823,27,4103123,5770227271275⟩,
    ⟨2979,1609,2874,28,4279776,6896048217418⟩]) (by decide +kernel)
theorem box14_10 : Contact.GridCertificate 132102 10 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6648,2526,5427,58,1413655,62773020663166⟩,
    ⟨7259,2758,5928,63,1506111,89437231644240⟩,
    ⟨7259,2758,5961,63,1598567,90682084510973⟩,
    ⟨6648,2526,5479,57,1691022,64540012549360⟩,
    ⟨6648,2526,5509,57,1783478,65421119345636⟩,
    ⟨6648,2526,5523,56,1875933,66134845349330⟩,
    ⟨6648,2526,5553,56,1968389,67029327835372⟩,
    ⟨5425,2062,4545,45,2060844,30061319851179⟩,
    ⟨6648,2526,5596,55,2153300,68665746392650⟩,
    ⟨6113,2323,5164,50,2245755,49681434311635⟩,
    ⟨6648,2526,5638,54,2338211,70331648525435⟩,
    ⟨6648,2526,5667,54,2430666,71226931601392⟩,
    ⟨6648,2526,5679,53,2523122,72028328525491⟩,
    ⟨6113,2445,5281,51,2615577,57316772705610⟩,
    ⟨4890,1956,4232,40,2708033,23710112909457⟩,
    ⟨4279,1712,3722,35,2800488,14069114288501⟩,
    ⟨5425,2170,4735,44,2892944,36815785876440⟩,
    ⟨6648,2659,5833,54,2985399,84138610570295⟩,
    ⟨4279,1712,3758,34,3077855,14563206556488⟩,
    ⟨4279,1712,3777,34,3170310,14744551909570⟩,
    ⟨4279,1797,3812,35,3262766,16361493526246⟩,
    ⟨4279,1797,3831,35,3355221,16562207138029⟩,
    ⟨3591,1508,3223,29,3447677,8295217720142⟩,
    ⟨4890,2152,4439,41,3540132,31688171844129⟩,
    ⟨4279,1883,3884,35,3632588,18760774028831⟩,
    ⟨4279,1883,3903,35,3725043,18986855666138⟩,
    ⟨4890,2249,4502,41,3817499,35758290597648⟩,
    ⟨4890,2249,4524,41,3909954,36188542303136⟩,
    ⟨5425,2496,5031,45,4002410,55514046277930⟩,
    ⟨4279,2054,3998,36,4094865,23594720736013⟩,
    ⟨4279,2140,4041,37,4187321,25911814674478⟩,
    ⟨3591,1796,3407,31,4279776,12987825422606⟩]) (by decide +kernel)
theorem box15_14 : Contact.GridCertificate 132102 14 15 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6645,2525,5514,52,1953483,70588901400123⟩,
    ⟨6645,2525,5538,52,2057287,71354144191668⟩,
    ⟨5422,2060,4536,42,2161091,31977930936974⟩,
    ⟨6110,2322,5132,47,2264894,52241468686503⟩,
    ⟨6645,2525,5609,51,2368698,74047705036835⟩,
    ⟨4888,1857,4139,37,2472502,21893463804802⟩,
    ⟨6645,2525,5651,50,2576306,75879396950512⟩,
    ⟨6645,2525,5680,50,2680109,76844480650088⟩,
    ⟨5422,2060,4644,40,2783913,34403786499593⟩,
    ⟨6603,2641,5722,51,2887717,84478072511859⟩,
    ⟨4857,1943,4221,37,2991521,24987821872284⟩,
    ⟨6603,2641,5762,50,3095324,86557599357909⟩,
    ⟨6603,2641,5792,50,3199128,87670331257130⟩,
    ⟨4857,1943,4266,36,3302931,25913202002095⟩,
    ⟨3567,1427,3140,26,3406735,7607256471891⟩,
    ⟨5259,2209,4684,40,3510538,40091566036521⟩,
    ⟨3481,1462,3106,26,3614342,7756569973569⟩,
    ⟨3481,1462,3122,26,3718146,7855274421617⟩,
    ⟨5259,2209,4732,39,3821950,41555590964145⟩,
    ⟨3400,1496,3092,26,3925753,8015529696098⟩,
    ⟨6294,2769,5748,48,4029557,95743037265516⟩,
    ⟨4630,2037,4242,35,4133360,28307742680091⟩,
    ⟨4524,2081,4184,35,4237164,28513267368376⟩,
    ⟨3959,1821,3663,30,4340967,16885364491431⟩,
    ⟨3871,1858,3616,30,4444771,17006116307302⟩,
    ⟨3871,1858,3634,30,4548575,17213661104941⟩,
    ⟨4327,2164,4093,34,4652379,29553276194827⟩,
    ⟨5921,3730,5828,54,4756182,167033603519351⟩,
    ⟨5921,3730,5831,53,4859986,169100610358245⟩,
    ⟨5921,3730,5863,53,4963789,171333429420933⟩,
    ⟨5921,3730,5883,52,5171396,174729192547600⟩]) (by decide +kernel)
theorem box14_8 : Contact.GridCertificate 132102 8 14 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6115,2324,4920,54,1236095,43227090041365⟩,
    ⟨7261,2759,5906,64,1415231,88355731108135⟩,
    ⟨6650,2527,5455,58,1594367,63619970116662⟩,
    ⟨6650,2527,5499,57,1773502,65168021410335⟩,
    ⟨4280,1626,3566,36,1952638,11418925348617⟩,
    ⟨6115,2324,5140,51,2131773,48866329603664⟩,
    ⟨4892,1859,4141,40,2310909,20455072567146⟩,
    ⟨6650,2527,5658,54,2400477,70995531593290⟩,
    ⟨4892,1859,4171,39,2490044,20988678241934⟩,
    ⟨6115,2446,5271,51,2579612,57087528396792⟩,
    ⟨5427,2171,4697,45,2669180,35828947738724⟩,
    ⟨4280,1712,3714,35,2758748,13993615164632⟩,
    ⟨3592,1437,3126,29,2848315,7016247264676⟩,
    ⟨5427,2171,4748,44,2937883,37093680459542⟩,
    ⟨4892,1957,4288,39,3027451,24746090737913⟩,
    ⟨4280,1712,3767,34,3117019,14647727522190⟩,
    ⟨4280,1798,3802,35,3206586,16271727008526⟩,
    ⟨4280,1798,3820,35,3296154,16461260843391⟩,
    ⟨4280,1798,3838,35,3385722,16651981587569⟩,
    ⟨3592,1580,3248,30,3475290,9118813758978⟩,
    ⟨5427,2388,4922,45,3564857,48220274412630⟩,
    ⟨4280,1883,3890,35,3654425,18829220880892⟩,
    ⟨4280,1969,3929,36,3743993,20789351653577⟩,
    ⟨2981,1371,2755,25,3923128,4958420986100⟩]) (by decide +kernel)
theorem box16_15 : Contact.GridCertificate 132102 15 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6163,2404,5320,46,2868361,64015630790258⟩,
    ⟨6163,2404,5327,44,3090002,65107751644204⟩,
    ⟨6163,2404,5359,43,3311642,66604025991505⟩,
    ⟨6163,2404,5390,42,3533282,68145892310811⟩,
    ⟨5942,2496,5282,43,3644102,68960430399300⟩,
    ⟨5942,2496,5309,43,3754922,69830409681089⟩,
    ⟨5942,2496,5312,42,3865743,70613941359003⟩,
    ⟨5942,2496,5339,42,3976563,71499497072996⟩,
    ⟨5942,2496,5341,41,4087383,72318180264275⟩,
    ⟨5942,2496,5367,41,4198203,73186507958254⟩,
    ⟨5942,2496,5409,41,4419843,74599068278046⟩,
    ⟨5671,2609,5258,41,4641483,75792853095653⟩,
    ⟨5671,2609,5280,40,4863124,77519869129588⟩,
    ⟨5423,2712,5147,40,5084764,78461165673463⟩,
    ⟨5090,2850,4950,40,5306404,78255718230055⟩,
    ⟨5090,2850,4969,39,5528044,80144225904511⟩]) (by decide +kernel)
theorem box16_14 : Contact.GridCertificate 132102 14 16 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6243,2435,5357,47,2724690,66249504503480⟩,
    ⟨6243,2435,5367,45,2943443,67425024725127⟩,
    ⟨6243,2435,5401,44,3162195,69002094278330⟩,
    ⟨6243,2435,5433,43,3380948,70595521071122⟩,
    ⟨6022,2529,5343,44,3599700,72100900338127⟩,
    ⟨6022,2529,5356,43,3709077,73216888207382⟩,
    ⟨6022,2529,5383,43,3818453,74127516135998⟩,
    ⟨6022,2529,5410,43,3927829,75043335205657⟩,
    ⟨6022,2529,5412,42,4037205,75871214781622⟩,
    ⟨6022,2529,5454,42,4255958,77323561974092⟩,
    ⟨5751,2645,5304,42,4474710,78695285375738⟩,
    ⟨5751,2645,5328,41,4693463,80514682121415⟩,
    ⟨5502,2751,5194,41,4912215,81566867639300⟩,
    ⟨5502,2751,5245,41,5130968,83538592563742⟩,
    ⟨5168,2894,5017,40,5349720,83537543511881⟩]) (by decide +kernel)
theorem box12_36 : Contact.GridCertificate 132102 36 12 180000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨6106,3053,6076,53,5231724,115153930797585⟩,
    ⟨5565,3116,5642,48,5707128,106111808859080⟩,
    ⟨5043,3177,5302,43,6657936,101320642609919⟩,
    ⟨4639,3224,4968,37,7608744,98070629290819⟩,
    ⟨4345,3259,4756,33,8559552,97161389021362⟩]) (by decide +kernel)
end Pine71.Biv
end
end UnitElevate6
end

section
set_option autoImplicit false

section UnitUplandFold
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Pine71.Biv
open Pine71.Bevel Pine71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

theorem short_columns {d a w L n : ℕ} (hd : 0 < d) :
    volume a w w w L d n = volume (min a (n/d)) w w w L d n := by
  symm
  unfold volume
  apply sum_subset
  · intro x hx
    rw [tile] at hx ⊢
    exact ⟨le_trans hx.1 (min_le_left ..),hx.2⟩
  intro x hx hy
  rw [tile] at hx hy
  have ht : ¬ x.degree ≤ n/d := fun he => hy ⟨le_min hx.1 he,hx.2⟩
  rw [Nat.le_div_iff_mul_le hd,mul_comm] at ht
  exact Nat.sub_eq_zero_of_le (le_of_not_ge ht)

def cutFee (d L b u a w y r m e δ : ℕ) :=
  let n := Contact.limitAt d L m e
  let v := min (a-b) ((n-L)/d)
  let c := a+w-y
  decide (0<d ∧ d*a≤n ∧
    easy a w (a+w-c) 0 ∧ easy v (w-u) (v+(w-u)-(c-r)) 0 ∧
    262144*δ+(n-L)*valueCount v (w-u) (w-u) (w-u) (c-r)+d*valueDegree a w w w c <
    n*valueCount a w w w c + d*valueDegree v (w-u) (w-u) (w-u) (c-r))

theorem cutFee_sound (h : cutFee d L b u a w y r m e δ=true) :
    advantage b u a w y r d (Contact.limitAt d L m e) L δ := by
  simp only [cutFee,decide_eq_true_eq] at h
  obtain ⟨hd,ha,h₁,h₂,hn⟩ := h
  have hv : d*min (a-b) ((Contact.limitAt d L m e-L)/d) ≤ Contact.limitAt d L m e-L := by
    rw [mul_comm,←Nat.le_div_iff_mul_le hd]
    exact min_le_right ..
  have h₃ := column_identity ha h₁
  have h₄ := column_identity hv h₂
  unfold advantage
  rw [short_columns (a:=a-b) hd]
  omega

def cutInterval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178315 ∧ e*(l+178315-d)+l≤m*178315) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178323)/178315
    Contact.Tight d b u n a w t ∧ Contact.limitAt d i m e ≤ t*178315)) &&
  meter b u a w y r m e δ &&
  cutFee d i b u a w y r m e δ && cutFee d l b u a w y r m e δ

theorem cutInterval_sound (h : cutInterval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.RidgeSupply d b u n r j := by
  simp only [cutInterval,Bool.and_eq_true,decide_eq_true_eq] at h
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
    (cutFee_sound h₁) (cutFee_sound h₂)


def cutList (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => decide (hi < i)
  | i,hi,t::ts => cutInterval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      cutList d b u n r (t.edge+1) hi ts

theorem cutList_sound {ts : List SlopeStep} (h : cutList d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.RidgeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [cutList,decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [cutList,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact cutInterval_sound h.1 hi hj
    exact ih h.2 (by omega)

end Pine71.Biv
end
end
end UnitUplandFold

section UnitUplandRapid
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
section
noncomputable section
namespace Pine71.Biv
open Pine71.Bevel Pine71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}


def quickMin (a b : ℕ) := match Nat.ble a b with
  | true => a
  | false => b

theorem quickMin_eq (a b : ℕ) : quickMin a b = min a b := by
  by_cases h : a≤b
  · rw [quickMin,Nat.ble_eq.mpr h,min_eq_left h]
  · have hh : Nat.ble a b=false := Bool.eq_false_iff.mpr fun hxy => h (Nat.ble_eq.mp hxy)
    rw [quickMin,hh,min_eq_right (by omega)]

def quickSum (a b c d e f n : ℕ) :=
  let s := Nat.mul n (Nat.sub n 1)
  let p := Nat.mul s (Nat.sub (Nat.mul 2 n) 1)
  let g := Nat.mul (Nat.mul 15 s) s
  Nat.sub (Nat.add (Nat.add (Nat.add (Nat.add
    (Nat.mul (Nat.mul (Nat.mul 60 n) a) d) (Nat.mul (Nat.mul (Nat.mul 30 s) b) d))
    (Nat.mul (Nat.mul 10 p) (Nat.add (Nat.mul a f) (Nat.mul c d))))
    (Nat.mul (Nat.mul g b) f))
    (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 p) (Nat.sub (Nat.mul 3 s) 1)) c) f))
    (Nat.mul e (Nat.add (Nat.add (Nat.mul (Nat.mul 30 s) a) (Nat.mul (Nat.mul 10 p) b)) (Nat.mul g c)))

theorem quickSum_eq (a b c d e f n : ℕ) : quickSum a b c d e f n = rowNumerator a b c d e f n := rfl

def quickRow (n v x r : ℕ) :=
  let t := Nat.sub x (Nat.mul v r)
  let q := Nat.div t 4
  let a := Nat.add (Nat.div r 2) 1
  let b := Nat.add (Nat.div (Nat.add r 1) 2) 1
  let d := Nat.sub t (Nat.mul 2 q)
  quickSum (Nat.mul a b) (Nat.mul 2 (Nat.add a b)) 4 (Nat.mul (Nat.add q 1) d)
    (Nat.mul v (Nat.add d (Nat.mul 2 (Nat.add q 1)))) (Nat.mul 2 (Nat.pow v 2))
    (quickMin (Nat.div (Nat.sub (Nat.add n 3) r) 4) (Nat.add (Nat.div q v) 1))

theorem quickRow_eq (n v x r : ℕ) : quickRow n v x r = ticketRow n v x r := by
  unfold quickRow ticketRow
  simp only [quickSum_eq,quickMin_eq]
  rfl

def quickSpan (n v x : ℕ) :=
  Nat.div (Nat.add (Nat.add (quickRow n v x 0) (quickRow n v x 2))
    (Nat.add (quickRow n v x 1) (quickRow n v x 3))) 60

theorem quickSpan_eq (n v x : ℕ) : quickSpan n v x = fastSpan n v x := by
  simp only [quickSpan,quickRow_eq]
  rfl

def quickLine (a w y m : ℕ) := fastLine a w y m

theorem quickLine_eq (a w y m : ℕ) : quickLine a w y m = fastLine a w y m := rfl

def easyN (a w y m : ℕ) :=
  Nat.ble (Nat.mul 2 w) a && Nat.ble (Nat.mul 2 y) w &&
    Nat.ble (Nat.add (Nat.mul 3 m) (Nat.mul 5 y)) (Nat.add (Nat.mul 3 a) w)
theorem easyN_eq (a w y m : ℕ) : easyN a w y m = true ↔ easy a w y m := by
  simp only [easyN,Bool.and_eq_true,Nat.ble_eq,and_assoc]
  rfl

def testN (b u a w y l t j δ : ℕ) :=
  let A := Nat.sub a b
  let W := Nat.sub w u
  let T := Nat.sub t j
  let G := Nat.add b u
  let z := quickMin y (Nat.div (Nat.sub (Nat.add (Nat.mul 3 A) W) (Nat.mul 3 t)) 5)
  let v := Nat.sub (Nat.add z l) G
  let cost := quickLine A W v T
  let supply := Nat.add (quickLine a w z t) δ
  Nat.ble G (Nat.add l z) && easyN a w z t && easyN A W v T &&
    Nat.ble cost supply && Nat.ble w a && Nat.ble W A &&
    Nat.ble (costFast a w t) (Nat.add (Nat.sub supply cost) (costFast A W T))

theorem testN_true (b u a w y l t j δ : ℕ) : testN b u a w y l t j δ = true ↔
    testOrder b u a w y l t j δ = true := by
  simp only [testN,testOrder,step,Bevel.Flat.bulkTest,Bool.and_eq_true,easyN_eq,Nat.ble_eq,
    quickMin_eq,quickLine_eq,decide_eq_true_eq,and_assoc]
  rfl

def fastMeter (b u a w y r m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ r≤a+w-y) && hotTest (a-b) (w-u) m &&
  Flat.check (fun j => testN b u a w y r (Nat.sub m (Nat.mul e j)) j δ) (b+u+1)
theorem fastMeter_sound (h : fastMeter b u a w y r m e δ=true) :
    meter b u a w y r m e δ=true := by
  have he : (fun j => testN b u a w y r (Nat.sub m (Nat.mul e j)) j δ) =
      fun j => testOrder b u a w y r (m-e*j) j δ := by
    funext j
    exact Bool.eq_iff_iff.mpr (testN_true ..)
  rw [fastMeter,he] at h
  exact h

def fastInterval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178315 ∧ e*(l+178315-d)+l≤m*178315) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178323)/178315
    Contact.Tight d b u n a w t ∧ Contact.limitAt d i m e ≤ t*178315)) &&
  fastMeter b u a w y r m e δ &&
  cutFee d i b u a w y r m e δ && cutFee d l b u a w y r m e δ

theorem fastInterval_sound (h : fastInterval b u d r n i l a w y m e δ=true)
    (hi : i≤j) (hl : j≤l) : Contact.RidgeSupply d b u n r j := by
  simp only [fastInterval,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨h₃,hd,hb⟩,hm⟩,h₁⟩,h₂⟩ := h
  change allowed d l m e at h₃
  obtain ⟨htight,hi'⟩ := hb
  refine ⟨_,_,_,_,_,_,_,fastMeter_sound hm,?_,htight,le_trans ?_ hi'⟩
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
    (cutFee_sound h₁) (cutFee_sound h₂)


def rapidRows (d b u n r : ℕ) : ℕ → ℕ → List SlopeStep → Bool
  | i,hi,[] => decide (hi < i)
  | i,hi,t::ts => fastInterval b u d r n i t.edge t.a t.w t.y t.m t.e t.fee &&
      rapidRows d b u n r (t.edge+1) hi ts

theorem rapidRows_sound {ts : List SlopeStep} (h : rapidRows d b u n r i l ts = true)
    (hi : i ≤ j) (hl : j ≤ l) : Contact.RidgeSupply d b u n r j := by
  induction ts generalizing i with
  | nil =>
    rw [rapidRows,decide_eq_true_eq] at h
    omega
  | cons t ts ih =>
    rw [rapidRows,Bool.and_eq_true] at h
    by_cases hj : j ≤ t.edge
    · exact fastInterval_sound h.1 hi hj
    exact ih h.2 (by omega)

end Pine71.Biv
end
end
end UnitUplandRapid

section UnitMapleRidge0
set_option maxHeartbeats 44000000
set_option maxRecDepth 30000
noncomputable section
namespace Pine71.Biv
private theorem rise14at24g0 : rapidRows 132102 24 14 180000000000000000 24 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,745,3213571,127689920371694⟩,
  ⟨7435,2872,6565,57,747,3256262,127946988719840⟩,
  ⟨7407,2879,6558,57,749,3298954,128202379471406⟩,
  ⟨7379,2886,6551,57,750,3341645,128456408035236⟩,
  ⟨7351,2893,6545,57,752,3384337,128759379486330⟩,
  ⟨7324,2900,6538,57,754,3427028,129014863772842⟩,
  ⟨7298,2907,6513,56,756,3469719,129333855306434⟩,
  ⟨7271,2914,6507,56,758,3512410,129639545081893⟩] = true := by decide +kernel
private theorem rise14at24g1 : rapidRows 132102 24 14 180000000000000000 25 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,745,3213571,127694662206938⟩,
  ⟨7435,2872,6565,57,747,3256262,127951993219920⟩,
  ⟨7407,2879,6558,57,1065,3298954,128085236284275⟩,
  ⟨7379,2886,6551,57,750,3341645,128461922937036⟩,
  ⟨7351,2893,6545,57,752,3384337,128764694031650⟩,
  ⟨7324,2900,6519,56,754,3427028,129031483238408⟩,
  ⟨7298,2907,6513,56,756,3469719,129339204859006⟩,
  ⟨7271,2914,6507,56,758,3512410,129645171825312⟩] = true := by decide +kernel
private theorem rise14at24g2 : rapidRows 132102 24 14 180000000000000000 26 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127594535188186⟩,
  ⟨7435,2872,6565,57,1063,3256262,127846374403374⟩,
  ⟨7407,2879,6558,57,1065,3298954,128096801728371⟩,
  ⟨7379,2886,6551,57,1068,3341645,128347692856261⟩,
  ⟨7351,2893,6545,57,752,3384337,128770017362250⟩,
  ⟨7324,2900,6519,56,754,3427028,129036584322942⟩,
  ⟨7298,2907,6513,56,756,3469719,129344580312698⟩,
  ⟨7271,2914,6507,56,758,3512410,129650825562368⟩] = true := by decide +kernel
private theorem rise14at24g3 : rapidRows 132102 24 14 180000000000000000 27 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127604806728437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127857321691869⟩,
  ⟨7407,2879,6558,57,1065,3298954,128108412306036⟩,
  ⟨7379,2886,6551,57,1068,3341645,128358683457597⟩,
  ⟨7351,2893,6545,57,1070,3384337,128659191988746⟩,
  ⟨7324,2900,6519,56,754,3427028,129041710316472⟩,
  ⟨7298,2907,6513,56,756,3469719,129349964392388⟩,
  ⟨7271,2914,6507,56,758,3512410,129656488950868⟩] = true := by decide +kernel
private theorem rise14at24g4 : rapidRows 132102 24 14 180000000000000000 28 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127615119561437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127868268980364⟩,
  ⟨7407,2879,6558,57,1065,3298954,128120022883701⟩,
  ⟨7379,2886,6551,57,1068,3341645,128369717500045⟩,
  ⟨7351,2893,6545,57,1070,3384337,128670893229586⟩,
  ⟨7324,2900,6538,57,1073,3427028,128922192674547⟩,
  ⟨7298,2907,6513,56,756,3469719,129355374489201⟩,
  ⟨7271,2914,6507,56,1078,3512410,129540909304818⟩] = true := by decide +kernel
private theorem rise14at24g5 : rapidRows 132102 24 14 180000000000000000 29 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127625432394437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127879259581700⟩,
  ⟨7407,2879,6558,57,1065,3298954,128131678726776⟩,
  ⟨7379,2886,6551,57,1068,3341645,128381916654478⟩,
  ⟨7351,2893,6545,57,1070,3384337,128682640000546⟩,
  ⟨7324,2900,6538,57,1073,3427028,128934638472075⟩,
  ⟨7298,2907,6513,56,1076,3469719,129250995776866⟩,
  ⟨7271,2914,6507,56,1078,3512410,129553402787394⟩] = true := by decide +kernel
private theorem rise14at24g6 : rapidRows 132102 24 14 180000000000000000 30 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127635786644437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127890250183036⟩,
  ⟨7407,2879,6558,57,1065,3298954,128143334569851⟩,
  ⟨7379,2886,6551,57,1068,3341645,128394314903461⟩,
  ⟨7351,2893,6545,57,1070,3384337,128694386771506⟩,
  ⟨7324,2900,6519,56,1073,3427028,128958265845394⟩,
  ⟨7298,2907,6513,56,1076,3469719,129262834006676⟩,
  ⟨7271,2914,6507,56,1078,3512410,129565944092044⟩] = true := by decide +kernel
private theorem rise14at24g7 : rapidRows 132102 24 14 180000000000000000 31 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127646140894437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127901284225484⟩,
  ⟨7407,2879,6558,57,1065,3298954,128155035810691⟩,
  ⟨7379,2886,6551,57,1068,3341645,128406713152444⟩,
  ⟨7351,2893,6545,57,1070,3384337,128706179205456⟩,
  ⟨7324,2900,6519,56,1073,3427028,128969430984354⟩,
  ⟨7298,2907,6513,56,1076,3469719,129274672236486⟩,
  ⟨7271,2914,6507,56,1078,3512410,129578485396694⟩] = true := by decide +kernel
private theorem rise14at24g8 : rapidRows 132102 24 14 180000000000000000 32 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127656536686187⟩,
  ⟨7435,2872,6565,57,1063,3256262,127912318267932⟩,
  ⟨7407,2879,6558,57,1065,3298954,128166737051531⟩,
  ⟨7379,2886,6551,57,1068,3341645,128419158949972⟩,
  ⟨7351,2893,6545,57,1070,3384337,128718414872649⟩,
  ⟨7324,2900,6519,56,1073,3427028,128980640080554⟩,
  ⟨7298,2907,6513,56,1076,3469719,129286556395542⟩,
  ⟨7271,2914,6507,56,1078,3512410,129591074660444⟩] = true := by decide +kernel
private theorem rise14at24g9 : rapidRows 132102 24 14 180000000000000000 33 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127666932477937⟩,
  ⟨7435,2872,6565,57,1063,3256262,127923395880270⟩,
  ⟨7407,2879,6558,57,1065,3298954,128178483822491⟩,
  ⟨7379,2886,6551,57,1068,3341645,128431604747500⟩,
  ⟨7351,2893,6525,56,1070,3384337,128684256706591⟩,
  ⟨7324,2900,6519,56,1073,3427028,128991849176754⟩,
  ⟨7298,2907,6513,56,1076,3469719,129298440554598⟩,
  ⟨7271,2914,6507,56,1078,3512410,129603663924194⟩] = true := by decide +kernel
private theorem rise14at24g10 : rapidRows 132102 24 14 180000000000000000 34 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127677369936187⟩,
  ⟨7435,2872,6565,57,1063,3256262,127934473492608⟩,
  ⟨7407,2879,6558,57,1065,3298954,128190230593451⟩,
  ⟨7379,2886,6532,56,1068,3341645,128436314528141⟩,
  ⟨7351,2893,6525,56,1070,3384337,128694819916342⟩,
  ⟨7324,2900,6519,56,1073,3427028,129003102359989⟩,
  ⟨7298,2907,6513,56,1076,3469719,129310370776286⟩,
  ⟨7271,2914,6507,56,1078,3512410,129616301284594⟩] = true := by decide +kernel
private theorem rise14at24g11 : rapidRows 132102 24 14 180000000000000000 35 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127687807394437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127945594803614⟩,
  ⟨7407,2879,6558,57,1065,3298954,128202023027401⟩,
  ⟨7379,2886,6532,56,1068,3341645,128447479667101⟩,
  ⟨7351,2893,6525,56,1070,3384337,128705425294595⟩,
  ⟨7324,2900,6519,56,1073,3427028,129014355543224⟩,
  ⟨7298,2907,6513,56,1076,3469719,129322300997974⟩,
  ⟨7271,2914,6507,56,1078,3512410,129628938644994⟩] = true := by decide +kernel
private theorem rise14at24g12 : rapidRows 132102 24 14 180000000000000000 36 (132102*24) 3512410 [
  ⟨7463,2865,6572,57,1060,3213571,127698286644437⟩,
  ⟨7435,2872,6565,57,1063,3256262,127956716114620⟩,
  ⟨7407,2879,6558,57,1065,3298954,128213815461351⟩,
  ⟨7379,2886,6532,56,1068,3341645,128458688763301⟩,
  ⟨7351,2893,6525,56,1070,3384337,128717036162500⟩,
  ⟨7324,2900,6519,56,1073,3427028,129025652943289⟩,
  ⟨7298,2907,6513,56,1076,3469719,129334277416197⟩,
  ⟨7271,2914,6507,56,1078,3512410,129641624239594⟩] = true := by decide +kernel
private theorem rise14at24g13 : rapidRows 132102 24 14 180000000000000000 37 (132102*24) 3512410 [
  ⟨7626,2820,6688,56,1382,3256262,130132147974432⟩,
  ⟨7626,2857,6702,56,1400,3298954,134136892921910⟩,
  ⟨7626,2876,6734,57,1409,3341645,136513188127306⟩,
  ⟨7606,2887,6734,57,1415,3384337,137515595677413⟩,
  ⟨7324,2900,6519,56,1073,3427028,129036950343354⟩,
  ⟨7298,2907,6513,56,1076,3469719,129346253834420⟩,
  ⟨7271,2914,6507,56,1078,3512410,129654309834194⟩] = true := by decide +kernel
private theorem rise14at24g14 : rapidRows 132102 24 14 180000000000000000 38 (132102*24) 3512410 [
  ⟨7626,2820,6688,56,1382,3256262,130147659643354⟩,
  ⟨7626,2857,6715,56,1400,3341645,134790608372771⟩,
  ⟨7606,2887,6728,56,1415,3427028,138200005000299⟩,
  ⟨7549,2902,6713,56,1422,3512410,138824571097543⟩] = true := by decide +kernel

theorem rise14at24 : Contact.RidgeGrid 132102 24 14 180000000000000000 := by
  refine split_ridge (l:=3512410) (by decide +kernel) ?_ (ts:=[
  ⟨6796,2854,6114,54,3515931,108415137471554⟩,
  ⟨6796,2854,6116,54,3522973,108502612947701⟩,
  ⟨6796,2854,6119,54,3537057,108633891665746⟩,
  ⟨6796,2854,6123,54,3551141,108809052172844⟩,
  ⟨6796,2854,6128,54,3565224,109028199102416⟩,
  ⟨6796,2854,6132,54,3579308,109203673575237⟩,
  ⟨6223,2614,5609,49,3593392,76875009751730⟩,
  ⟨6223,2614,5616,49,3621559,77112010037310⟩,
  ⟨6223,2614,5623,49,3649727,77349367840507⟩,
  ⟨6223,2614,5631,49,3677894,77621071085422⟩,
  ⟨6223,2614,5639,49,3706062,77893239994373⟩,
  ⟨6796,2854,6155,53,3734229,111133721371995⟩,
  ⟨6796,2854,6169,53,3790564,111756313146276⟩,
  ⟨6796,2854,6185,53,3846899,112469917606462⟩,
  ⟨6223,2614,5668,48,3903234,79622549776783⟩,
  ⟨5559,2446,5101,44,3959569,55911048231787⟩,
  ⟨6045,2660,5566,48,4015904,78778706707551⟩,
  ⟨6045,2660,5582,48,4072238,79337368251305⟩,
  ⟨6601,2904,6113,52,4184908,114060938634308⟩,
  ⟨6045,2660,5612,47,4297578,81218620542455⟩,
  ⟨4796,2206,4493,38,4410248,35575796834107⟩,
  ⟨6398,3199,6084,53,4522917,135530178304823⟩,
  ⟨6398,3199,6118,53,4635587,137398565824918⟩,
  ⟨6398,3199,6124,52,4748257,139172218803684⟩,
  ⟨6398,3199,6181,52,4973596,142383266014597⟩,
  ⟨6398,3199,6185,50,5198936,145806970800360⟩,
  ⟨5929,3320,5871,49,5424275,139326498782466⟩,
  ⟨5461,3440,5533,46,5874954,133517106265726⟩,
  ⟨5461,3440,5576,44,6325633,140017195972938⟩,
  ⟨5089,3537,5338,42,6776312,135940024225439⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at24g0 hj hj'
  · exact rapidRows_sound rise14at24g1 hj hj'
  · exact rapidRows_sound rise14at24g2 hj hj'
  · exact rapidRows_sound rise14at24g3 hj hj'
  · exact rapidRows_sound rise14at24g4 hj hj'
  · exact rapidRows_sound rise14at24g5 hj hj'
  · exact rapidRows_sound rise14at24g6 hj hj'
  · exact rapidRows_sound rise14at24g7 hj hj'
  · exact rapidRows_sound rise14at24g8 hj hj'
  · exact rapidRows_sound rise14at24g9 hj hj'
  · exact rapidRows_sound rise14at24g10 hj hj'
  · exact rapidRows_sound rise14at24g11 hj hj'
  · exact rapidRows_sound rise14at24g12 hj hj'
  · exact rapidRows_sound rise14at24g13 hj hj'
  · exact rapidRows_sound rise14at24g14 hj hj'
private theorem rise14at29g0 : rapidRows 132102 29 14 180000000000000000 29 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,490,3962609,68841880738431⟩,
  ⟨5951,2513,5479,46,488,4093738,69008380867180⟩] = true := by decide +kernel
private theorem rise14at29g1 : rapidRows 132102 29 14 180000000000000000 30 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,570,3962609,68830851664361⟩,
  ⟨5951,2513,5479,46,513,4093738,69006220269752⟩] = true := by decide +kernel
private theorem rise14at29g2 : rapidRows 132102 29 14 180000000000000000 31 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,515,3962609,68841789893859⟩,
  ⟨5951,2513,5479,46,594,4093738,68994152516966⟩] = true := by decide +kernel
private theorem rise14at29g3 : rapidRows 132102 29 14 180000000000000000 32 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,595,3962609,68831788956951⟩,
  ⟨5951,2513,5479,46,538,4093738,69006615948905⟩] = true := by decide +kernel
private theorem rise14at29g4 : rapidRows 132102 29 14 180000000000000000 33 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,675,3962609,68820849004428⟩,
  ⟨5951,2513,5479,46,619,4093738,68995893143715⟩] = true := by decide +kernel
private theorem rise14at29g5 : rapidRows 132102 29 14 180000000000000000 34 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,755,3962609,68809377513271⟩,
  ⟨5951,2513,5479,46,699,4093738,68984556008765⟩] = true := by decide +kernel
private theorem rise14at29g6 : rapidRows 132102 29 14 180000000000000000 35 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,835,3962609,68797776212961⟩,
  ⟨5951,2513,5479,46,779,4093738,68972901375883⟩] = true := by decide +kernel
private theorem rise14at29g7 : rapidRows 132102 29 14 180000000000000000 36 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,915,3962609,68786326688171⟩,
  ⟨5951,2513,5479,46,860,4093738,68961133221380⟩] = true := by decide +kernel
private theorem rise14at29g8 : rapidRows 132102 29 14 180000000000000000 37 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,995,3962609,68775236129905⟩,
  ⟨5951,2513,5479,46,940,4093738,68950045516512⟩] = true := by decide +kernel
private theorem rise14at29g9 : rapidRows 132102 29 14 180000000000000000 38 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,1075,3962609,68764741852673⟩,
  ⟨5951,2513,5479,46,1021,4093738,68939318973592⟩] = true := by decide +kernel
private theorem rise14at29g10 : rapidRows 132102 29 14 180000000000000000 39 (132102*29) 4093738 [
  ⟨6023,2499,5498,46,1155,3962609,68755294527081⟩,
  ⟨5951,2513,5479,46,1101,4093738,68929747356742⟩] = true := by decide +kernel
private theorem rise14at29g11 : rapidRows 132102 29 14 180000000000000000 40 (132102*29) 4093738 [
  ⟨5812,2411,5330,44,1044,4093738,60524399282028⟩] = true := by decide +kernel
private theorem rise14at29g12 : rapidRows 132102 29 14 180000000000000000 41 (132102*29) 4093738 [
  ⟨5812,2411,5330,44,1181,4093738,60504272727174⟩] = true := by decide +kernel
private theorem rise14at29g13 : rapidRows 132102 29 14 180000000000000000 42 (132102*29) 4093738 [
  ⟨6023,2499,5509,45,1225,4093738,69815096141859⟩] = true := by decide +kernel
private theorem rise14at29g14 : rapidRows 132102 29 14 180000000000000000 43 (132102*29) 4093738 [
  ⟨6165,2471,5614,45,1211,4093738,71534924444838⟩] = true := by decide +kernel

theorem rise14at29 : Contact.RidgeGrid 132102 29 14 180000000000000000 := by
  refine split_ridge (l:=4093738) (by decide +kernel) ?_ (ts:=[
  ⟨5787,2546,5334,45,4101231,66995329763857⟩,
  ⟨5787,2546,5336,45,4116217,67057263067588⟩,
  ⟨5974,2509,5479,45,4131203,69529594179316⟩,
  ⟨5787,2546,5352,45,4191147,67555212035710⟩,
  ⟨5787,2546,5367,45,4251092,68023654113131⟩,
  ⟨5787,2546,5383,45,4311036,68525043710849⟩,
  ⟨5497,2419,5118,42,4430926,56410027685679⟩,
  ⟨5611,2581,5282,44,4550815,67948387825289⟩,
  ⟨5611,2581,5283,43,4670704,68800182016313⟩,
  ⟨5611,2581,5312,43,4790593,69735570086707⟩,
  ⟨5288,2644,5094,42,5030372,66799927540170⟩,
  ⟨5288,2644,5119,41,5270150,68543585797185⟩,
  ⟨4868,2726,4800,39,5509928,63871675716931⟩,
  ⟨4868,2726,4819,38,5749706,65537093568465⟩,
  ⟨4456,2807,4533,36,6229263,61480301167743⟩,
  ⟨4456,2807,4592,35,6708819,64619984846824⟩,
  ⟨4130,2870,4390,32,7667932,63676485294492⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at29g0 hj hj'
  · exact rapidRows_sound rise14at29g1 hj hj'
  · exact rapidRows_sound rise14at29g2 hj hj'
  · exact rapidRows_sound rise14at29g3 hj hj'
  · exact rapidRows_sound rise14at29g4 hj hj'
  · exact rapidRows_sound rise14at29g5 hj hj'
  · exact rapidRows_sound rise14at29g6 hj hj'
  · exact rapidRows_sound rise14at29g7 hj hj'
  · exact rapidRows_sound rise14at29g8 hj hj'
  · exact rapidRows_sound rise14at29g9 hj hj'
  · exact rapidRows_sound rise14at29g10 hj hj'
  · exact rapidRows_sound rise14at29g11 hj hj'
  · exact rapidRows_sound rise14at29g12 hj hj'
  · exact rapidRows_sound rise14at29g13 hj hj'
  · exact rapidRows_sound rise14at29g14 hj hj'
private theorem rise13at31g0 : rapidRows 132102 31 13 195000000000000000 31 (132102*31) 4337454 [
  ⟨6132,2761,5764,51,585,4216587,86650242490913⟩,
  ⟨6285,2873,5919,52,557,4277021,99381853921441⟩,
  ⟨6250,2879,5911,52,559,4337454,99462822673657⟩] = true := by decide +kernel
private theorem rise13at31g1 : rapidRows 132102 31 13 195000000000000000 32 (132102*31) 4337454 [
  ⟨6355,2862,6013,53,698,4337454,101491602017285⟩] = true := by decide +kernel
private theorem rise13at31g2 : rapidRows 132102 31 13 195000000000000000 33 (132102*31) 4337454 [
  ⟨6355,2862,6013,53,790,4337454,101466173893232⟩] = true := by decide +kernel
private theorem rise13at31g3 : rapidRows 132102 31 13 195000000000000000 34 (132102*31) 4337454 [
  ⟨6355,2862,6013,53,881,4337454,101440301142426⟩] = true := by decide +kernel
private theorem rise13at31g4 : rapidRows 132102 31 13 195000000000000000 35 (132102*31) 4337454 [
  ⟨6355,2862,6013,53,819,4337454,101474661610695⟩] = true := by decide +kernel
private theorem rise13at31g5 : rapidRows 132102 31 13 195000000000000000 36 (132102*31) 4337454 [
  ⟨6355,2862,6013,53,910,4337454,101453969222164⟩] = true := by decide +kernel
private theorem rise13at31g6 : rapidRows 132102 31 13 195000000000000000 37 (132102*31) 4337454 [
  ⟨6355,2862,6013,53,1002,4337454,101434287224017⟩] = true := by decide +kernel
private theorem rise13at31g7 : rapidRows 132102 31 13 195000000000000000 38 (132102*31) 4337454 [
  ⟨6355,2862,5977,53,1093,4216587,99931173421685⟩,
  ⟨6285,2873,5937,52,1034,4337454,100036770270029⟩] = true := by decide +kernel
private theorem rise13at31g8 : rapidRows 132102 31 13 195000000000000000 39 (132102*31) 4337454 [
  ⟨6355,2862,5977,53,1185,4216587,99917518749220⟩,
  ⟨6285,2873,5937,52,1126,4337454,100020935745909⟩] = true := by decide +kernel
private theorem rise13at31g9 : rapidRows 132102 31 13 195000000000000000 40 (132102*31) 4337454 [
  ⟨6355,2862,5977,53,1276,4216587,99907682361976⟩,
  ⟨6285,2873,5937,52,1218,4337454,100007780336509⟩] = true := by decide +kernel
private theorem rise13at31g10 : rapidRows 132102 31 13 195000000000000000 41 (132102*31) 4337454 [
  ⟨6132,2761,5799,51,1162,4337454,87891241165821⟩] = true := by decide +kernel
private theorem rise13at31g11 : rapidRows 132102 31 13 195000000000000000 42 (132102*31) 4337454 [
  ⟨6355,2862,5989,52,1402,4337454,101390405117346⟩] = true := by decide +kernel
private theorem rise13at31g12 : rapidRows 132102 31 13 195000000000000000 43 (132102*31) 4337454 [
  ⟨6355,2862,5989,52,1402,4337454,101422366325417⟩] = true := by decide +kernel
private theorem rise13at31g13 : rapidRows 132102 31 13 195000000000000000 44 (132102*31) 4337454 [
  ⟨6355,2862,5989,52,1402,4337454,101454424239110⟩] = true := by decide +kernel

theorem rise13at31 : Contact.RidgeGrid 132102 31 13 195000000000000000 := by
  refine split_ridge (l:=4337454) (by decide +kernel) ?_ (ts:=[
  ⟨5945,2735,5610,49,4344779,81177165057839⟩,
  ⟨5945,2735,5613,49,4359430,81284587154312⟩,
  ⟨5945,2735,5620,49,4388731,81535500437592⟩,
  ⟨6257,2878,5914,51,4447333,100601821419687⟩,
  ⟨6257,2878,5944,51,4564537,101863269901374⟩,
  ⟨6257,2878,5978,51,4681742,103306675732863⟩,
  ⟨5878,2939,5674,49,4798946,96830367309724⟩,
  ⟨5878,2939,5732,49,5033354,99293158442578⟩,
  ⟨5878,2939,5765,48,5267763,101914266219568⟩,
  ⟨5388,3017,5369,45,5502171,93509634165341⟩,
  ⟨5388,3017,5440,44,5970988,97958386759417⟩,
  ⟨4910,3093,5141,40,6908622,94740062380368⟩,
  ⟨4537,3153,4851,35,7846256,92847573681928⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise13at31g0 hj hj'
  · exact rapidRows_sound rise13at31g1 hj hj'
  · exact rapidRows_sound rise13at31g2 hj hj'
  · exact rapidRows_sound rise13at31g3 hj hj'
  · exact rapidRows_sound rise13at31g4 hj hj'
  · exact rapidRows_sound rise13at31g5 hj hj'
  · exact rapidRows_sound rise13at31g6 hj hj'
  · exact rapidRows_sound rise13at31g7 hj hj'
  · exact rapidRows_sound rise13at31g8 hj hj'
  · exact rapidRows_sound rise13at31g9 hj hj'
  · exact rapidRows_sound rise13at31g10 hj hj'
  · exact rapidRows_sound rise13at31g11 hj hj'
  · exact rapidRows_sound rise13at31g12 hj hj'
  · exact rapidRows_sound rise13at31g13 hj hj'
end Pine71.Biv
end
end UnitMapleRidge0

section UnitMapleRidge1
set_option maxHeartbeats 44000000
set_option maxRecDepth 30000
noncomputable section
namespace Pine71.Biv
private theorem rise14at25g0 : rapidRows 132102 25 14 180000000000000000 25 (132102*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110163479408951⟩,
  ⟨7060,2791,6292,55,1033,3391260,110428386728177⟩,
  ⟨7032,2798,6285,55,1035,3435390,110648622824406⟩,
  ⟨7004,2804,6258,54,1037,3479520,110764241983802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111028555445302⟩,
  ⟨6951,2818,6246,54,1043,3567780,111291852561030⟩,
  ⟨6922,2823,6238,54,1045,3611910,111311020849052⟩,
  ⟨6898,2831,6234,54,1047,3656040,111737464626287⟩] = true := by decide +kernel
private theorem rise14at25g1 : rapidRows 132102 25 14 180000000000000000 26 (132102*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110174214198924⟩,
  ⟨7060,2791,6292,55,1033,3391260,110438699561177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110671830899267⟩,
  ⟨7004,2804,6258,54,1037,3479520,110774596233802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111039589487750⟩,
  ⟨6951,2818,6246,54,1043,3567780,111303553801870⟩,
  ⟨6922,2823,6238,54,1045,3611910,111323364967498⟩,
  ⟨6898,2831,6234,54,1047,3656040,111750505171651⟩] = true := by decide +kernel
private theorem rise14at25g2 : rapidRows 132102 25 14 180000000000000000 27 (132102*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110185075246044⟩,
  ⟨7060,2791,6292,55,1033,3391260,110449012394177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110681656357715⟩,
  ⟨7004,2804,6258,54,1037,3479520,110784992025552⟩,
  ⟨6977,2811,6252,54,1040,3523650,111050623530198⟩,
  ⟨6951,2818,6246,54,1043,3567780,111315255042710⟩,
  ⟨6922,2823,6238,54,1045,3611910,111335710422389⟩,
  ⟨6898,2831,6234,54,1047,3656040,111763548668579⟩] = true := by decide +kernel
private theorem rise14at25g3 : rapidRows 132102 25 14 180000000000000000 28 (132102*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110195936293164⟩,
  ⟨7060,2791,6292,55,1033,3391260,110459366644177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110691481816163⟩,
  ⟨7004,2804,6258,54,1037,3479520,110795387817302⟩,
  ⟨6977,2811,6252,54,1040,3523650,111061701142536⟩,
  ⟨6951,2818,6246,54,1043,3567780,111327001813670⟩,
  ⟨6922,2823,6238,54,1045,3611910,111348103278942⟩,
  ⟨6898,2831,6234,54,1047,3656040,111776641587628⟩] = true := by decide +kernel
private theorem rise14at25g4 : rapidRows 132102 25 14 180000000000000000 29 (132102*25) 3656040 [
  ⟨7087,2784,6298,55,1030,3347130,110206840397089⟩,
  ⟨7060,2791,6273,54,1033,3391260,110474504921427⟩,
  ⟨7032,2798,6266,54,1035,3435390,110701347215499⟩,
  ⟨7004,2804,6258,54,1037,3479520,110805825275552⟩,
  ⟨6977,2811,6252,54,1040,3523650,111072778754874⟩,
  ⟨6951,2818,6246,54,1043,3567780,111338748584630⟩,
  ⟨6922,2823,6238,54,1045,3611910,111360497208791⟩,
  ⟨6898,2831,6234,54,1047,3656040,111789737469648⟩] = true := by decide +kernel
private theorem rise14at25g5 : rapidRows 132102 25 14 180000000000000000 30 (132102*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110212050922083⟩,
  ⟨7060,2791,6273,54,1033,3391260,110483783842002⟩,
  ⟨7032,2798,6266,54,1035,3435390,110711212614835⟩,
  ⟨7004,2804,6258,54,1037,3479520,110816262733802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111083900065880⟩,
  ⟨6951,2818,6246,54,1043,3567780,111350541018580⟩,
  ⟨6922,2823,6238,54,1045,3611910,111372938678867⟩,
  ⟨6898,2831,6234,54,1047,3656040,111802882919628⟩] = true := by decide +kernel
private theorem rise14at25g6 : rapidRows 132102 25 14 180000000000000000 31 (132102*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110221836560921⟩,
  ⟨7060,2791,6273,54,1033,3391260,110493101026167⟩,
  ⟨7032,2798,6266,54,1035,3435390,110721118076830⟩,
  ⟨7004,2804,6258,54,1037,3479520,110826741983802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111095021376886⟩,
  ⟨6951,2818,6246,54,1043,3567780,111362333452530⟩,
  ⟨6922,2823,6238,54,1045,3611910,111385381226387⟩,
  ⟨6898,2831,6234,54,1047,3656040,111816031073608⟩] = true := by decide +kernel
private theorem rise14at25g7 : rapidRows 132102 25 14 180000000000000000 32 (132102*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110231622199759⟩,
  ⟨7060,2791,6273,54,1033,3391260,110502418210332⟩,
  ⟨7032,2798,6266,54,1035,3435390,110731023538825⟩,
  ⟨7004,2804,6258,54,1037,3479520,110837221233802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111106186515846⟩,
  ⟨6951,2818,6246,54,1043,3567780,111374171682340⟩,
  ⟨6922,2823,6238,54,1045,3611910,111397871452707⟩,
  ⟨6898,2831,6234,54,1047,3656040,111829228941408⟩] = true := by decide +kernel
private theorem rise14at25g8 : rapidRows 132102 25 14 180000000000000000 33 (132102*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110241447658207⟩,
  ⟨7060,2791,6273,54,1033,3391260,110511773776428⟩,
  ⟨7032,2798,6266,54,1035,3435390,110740969185250⟩,
  ⟨7004,2804,6258,54,1037,3479520,110847742400802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111117351654806⟩,
  ⟨6951,2818,6246,54,1043,3567780,111386009912150⟩,
  ⟨6922,2823,6238,54,1045,3611910,111410362490227⟩,
  ⟨6898,2831,6234,54,1047,3656040,111842429523618⟩] = true := by decide +kernel
private theorem rise14at25g9 : rapidRows 132102 25 14 180000000000000000 34 (132102*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110251273116655⟩,
  ⟨7060,2791,6273,54,1033,3391260,110521866644177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110750914831675⟩,
  ⟨7004,2804,6258,54,1037,3479520,110858263567802⟩,
  ⟨6977,2811,6252,54,1040,3523650,111128560751006⟩,
  ⟨6951,2818,6246,54,1043,3567780,111397894071206⟩,
  ⟨6922,2823,6238,54,1045,3611910,111422901345127⟩,
  ⟨6898,2831,6234,54,1047,3656040,111855679965528⟩] = true := by decide +kernel
private theorem rise14at25g10 : rapidRows 132102 25 14 180000000000000000 35 (132102*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110261138515991⟩,
  ⟨7060,2791,6273,54,1033,3391260,110532345894177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110760900784795⟩,
  ⟨7004,2804,6258,54,1037,3479520,110868826777553⟩,
  ⟨6977,2811,6252,54,1040,3523650,111139769847206⟩,
  ⟨6951,2818,6246,54,1043,3567780,111409778230262⟩,
  ⟨6922,2823,6238,54,1045,3611910,111435441014350⟩,
  ⟨6898,2831,6234,54,1047,3656040,111868932859794⟩] = true := by decide +kernel
private theorem rise14at25g11 : rapidRows 132102 25 14 180000000000000000 36 (132102*25) 3656040 [
  ⟨7087,2784,6279,54,1030,3347130,110271003915327⟩,
  ⟨7060,2791,6273,54,1033,3391260,110542867061177⟩,
  ⟨7032,2798,6266,54,1035,3435390,110770886737915⟩,
  ⟨7004,2804,6258,54,1037,3479520,110879389987304⟩,
  ⟨6977,2811,6252,54,1040,3523650,111151023030441⟩,
  ⟨6951,2818,6246,54,1043,3567780,111421708451950⟩,
  ⟨6922,2823,6238,54,1045,3611910,111448028639539⟩,
  ⟨6898,2831,6234,54,1047,3656040,111882235759659⟩] = true := by decide +kernel
private theorem rise14at25g12 : rapidRows 132102 25 14 180000000000000000 37 (132102*25) 3656040 [
  ⟨7337,2780,6483,55,1362,3347130,118057183094698⟩,
  ⟨7307,2786,6456,54,1365,3391260,118193774151668⟩,
  ⟨7278,2794,6448,54,1369,3435390,118486969555728⟩,
  ⟨7249,2801,6440,54,1372,3479520,118695659135253⟩,
  ⟨7220,2808,6432,54,1376,3523650,118902122862879⟩,
  ⟨7192,2815,6425,54,1368,3567780,119156761166428⟩,
  ⟨7164,2822,6418,54,1188,3611910,119467708396239⟩,
  ⟨7136,2829,6411,54,1168,3656040,119724792143775⟩] = true := by decide +kernel
private theorem rise14at25g13 : rapidRows 132102 25 14 180000000000000000 38 (132102*25) 3656040 [
  ⟨7337,2780,6478,54,1362,3391260,118706001595078⟩,
  ⟨7278,2794,6461,54,1369,3479520,119088988871367⟩,
  ⟨7220,2808,6446,54,1376,3567780,119554933738195⟩,
  ⟨7164,2822,6431,54,1383,3656040,120014517206150⟩] = true := by decide +kernel
private theorem rise14at25g14 : rapidRows 132102 25 14 180000000000000000 39 (132102*25) 3656040 [
  ⟨7337,2780,6505,54,1362,3479520,119935482696487⟩,
  ⟨7220,2808,6446,54,1376,3567780,119573957607115⟩,
  ⟨7164,2822,6431,54,1383,3656040,120035652913366⟩] = true := by decide +kernel

theorem rise14at25 : Contact.RidgeGrid 132102 25 14 180000000000000000 := by
  refine split_ridge (l:=3656040) (by decide +kernel) ?_ (ts:=[
  ⟨5988,2515,5414,47,3659606,66479618276582⟩,
  ⟨5988,2515,5415,47,3666738,66509903898110⟩,
  ⟨5988,2515,5417,47,3673870,66570495513836⟩,
  ⟨5988,2515,5420,47,3688134,66661433851203⟩,
  ⟨6538,2746,5915,51,3702398,94942310807728⟩,
  ⟨6538,2746,5921,51,3730926,95179552157420⟩,
  ⟨6538,2746,5929,51,3759454,95496326270444⟩,
  ⟨6538,2746,5938,51,3787983,95853314262394⟩,
  ⟨6538,2746,5946,51,3816511,96171184711538⟩,
  ⟨6538,2746,5960,51,3873568,96728696435125⟩,
  ⟨5988,2515,5456,46,3930625,68420737934440⟩,
  ⟨6680,2939,6142,53,3987682,117158911781230⟩,
  ⟨6680,2939,6159,53,4044739,117960485243807⟩,
  ⟨6680,2939,6176,53,4101796,118765318070545⟩,
  ⟨4743,2087,4389,37,4215909,30427835913145⟩,
  ⟨6490,2985,6073,52,4330023,118561492438889⟩,
  ⟨6490,2985,6079,51,4444137,120038022650346⟩,
  ⟨6490,2985,6112,51,4558251,121646291903266⟩,
  ⟨6490,2985,6117,50,4672364,123163125360074⟩,
  ⟨6141,3070,5915,50,4900591,119793190427911⟩,
  ⟨6141,3070,5949,49,5128818,122872309898278⟩,
  ⟨5681,3181,5609,47,5357046,116527930224609⟩,
  ⟨5681,3181,5637,46,5585273,119500257124350⟩,
  ⟨5226,3292,5336,44,6041727,114166357804750⟩,
  ⟨5226,3292,5373,42,6498182,119636135057826⟩,
  ⟨4864,3380,5096,39,6954636,115390381316476⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at25g0 hj hj'
  · exact rapidRows_sound rise14at25g1 hj hj'
  · exact rapidRows_sound rise14at25g2 hj hj'
  · exact rapidRows_sound rise14at25g3 hj hj'
  · exact rapidRows_sound rise14at25g4 hj hj'
  · exact rapidRows_sound rise14at25g5 hj hj'
  · exact rapidRows_sound rise14at25g6 hj hj'
  · exact rapidRows_sound rise14at25g7 hj hj'
  · exact rapidRows_sound rise14at25g8 hj hj'
  · exact rapidRows_sound rise14at25g9 hj hj'
  · exact rapidRows_sound rise14at25g10 hj hj'
  · exact rapidRows_sound rise14at25g11 hj hj'
  · exact rapidRows_sound rise14at25g12 hj hj'
  · exact rapidRows_sound rise14at25g13 hj hj'
  · exact rapidRows_sound rise14at25g14 hj hj'
private theorem rise13at30g0 : rapidRows 132102 30 13 195000000000000000 30 (132102*30) 4281941 [
  ⟨6494,2918,6061,55,1080,4003392,105489372295938⟩,
  ⟨6470,2921,6056,55,1081,4043185,105479526459375⟩,
  ⟨6446,2925,6027,54,1082,4082978,105495842433239⟩,
  ⟨6422,2929,6022,54,1084,4122770,105557174794759⟩,
  ⟨6400,2933,6018,54,1085,4162563,105662601907826⟩,
  ⟨6539,2959,6133,54,574,4202356,113041851341792⟩,
  ⟨6515,2963,6140,54,575,4281941,113664694999647⟩] = true := by decide +kernel
private theorem rise13at30g1 : rapidRows 132102 30 13 195000000000000000 31 (132102*30) 4281941 [
  ⟨6494,2918,6061,55,1080,4003392,105508199981163⟩,
  ⟨6470,2921,6056,55,1081,4043185,105498930935055⟩,
  ⟨6611,2947,6173,55,676,4082978,112854337588334⟩,
  ⟨6587,2951,6168,55,656,4122770,112937735510353⟩,
  ⟨6563,2955,6162,55,636,4162563,112975052202784⟩,
  ⟨6539,2959,6133,54,615,4202356,113034984605955⟩,
  ⟨6515,2963,6140,54,594,4281941,113663576118810⟩] = true := by decide +kernel
private theorem rise13at30g2 : rapidRows 132102 30 13 195000000000000000 32 (132102*30) 4281941 [
  ⟨6661,2939,6220,56,811,4043185,113310405718408⟩,
  ⟨6611,2947,6185,55,771,4122770,113370976814420⟩,
  ⟨6563,2955,6175,55,730,4202356,113539594189800⟩,
  ⟨6515,2963,6140,54,689,4281941,113641074403284⟩] = true := by decide +kernel
private theorem rise13at30g3 : rapidRows 132102 30 13 195000000000000000 33 (132102*30) 4281941 [
  ⟨6661,2939,6220,56,905,4043185,113283669594138⟩,
  ⟨6611,2947,6185,55,865,4122770,113344846791268⟩,
  ⟨6563,2955,6175,55,825,4202356,113513430237696⟩,
  ⟨6515,2963,6140,54,624,4281941,113664794327167⟩] = true := by decide +kernel
private theorem rise13at30g4 : rapidRows 132102 30 13 195000000000000000 34 (132102*30) 4281941 [
  ⟨6661,2939,6220,56,999,4043185,113257364093029⟩,
  ⟨6611,2947,6185,55,800,4122770,113378015312822⟩,
  ⟨6563,2955,6175,55,760,4202356,113545259995752⟩,
  ⟨6515,2963,6140,54,719,4281941,113645190413927⟩] = true := by decide +kernel
private theorem rise13at30g5 : rapidRows 132102 30 13 195000000000000000 35 (132102*30) 4281941 [
  ⟨6661,2939,6220,56,1093,4043185,113232653813337⟩,
  ⟨6611,2947,6185,55,895,4122770,113356239128982⟩,
  ⟨6563,2955,6175,55,854,4202356,113524034094118⟩,
  ⟨6515,2963,6140,54,814,4281941,113624294697351⟩] = true := by decide +kernel
private theorem rise13at30g6 : rapidRows 132102 30 13 195000000000000000 36 (132102*30) 4281941 [
  ⟨6511,2964,6086,55,1197,4043185,110060156182530⟩,
  ⟨6611,2947,6185,55,989,4122770,113335438064494⟩,
  ⟨6563,2955,6175,55,949,4202356,113502876712692⟩,
  ⟨6515,2963,6140,54,909,4281941,113603128647095⟩] = true := by decide +kernel
private theorem rise13at30g7 : rapidRows 132102 30 13 195000000000000000 37 (132102*30) 4281941 [
  ⟨6661,2939,6185,55,1123,4003392,112697637477228⟩,
  ⟨6636,2943,6179,55,1103,4043185,112736937355728⟩,
  ⟨6611,2947,6185,55,1083,4122770,113316145500171⟩,
  ⟨6563,2955,6175,55,1043,4202356,113483509095527⟩,
  ⟨6515,2963,6140,54,1003,4281941,113583018324549⟩] = true := by decide +kernel
private theorem rise13at30g8 : rapidRows 132102 30 13 195000000000000000 38 (132102*30) 4281941 [
  ⟨6511,2964,6086,55,1227,4043185,110094791502054⟩,
  ⟨6611,2947,6185,55,1177,4122770,113299065198193⟩,
  ⟨6563,2955,6175,55,1138,4202356,113466047502833⟩,
  ⟨6515,2963,6140,54,1098,4281941,113563992057777⟩] = true := by decide +kernel
private theorem rise13at30g9 : rapidRows 132102 30 13 195000000000000000 39 (132102*30) 4281941 [
  ⟨6511,2964,6111,55,1322,4122770,111198022553066⟩,
  ⟨6563,2955,6175,55,1232,4202356,113451906914917⟩,
  ⟨6515,2963,6140,54,1193,4281941,113546993829289⟩] = true := by decide +kernel
private theorem rise13at30g10 : rapidRows 132102 30 13 195000000000000000 40 (132102*30) 4281941 [
  ⟨6661,2939,6222,55,1405,4122770,114320550103012⟩,
  ⟨6563,2955,6151,54,1327,4202356,113410152456058⟩,
  ⟨6515,2963,6140,54,1288,4281941,113532136258716⟩] = true := by decide +kernel
private theorem rise13at30g11 : rapidRows 132102 30 13 195000000000000000 41 (132102*30) 4281941 [
  ⟨6661,2939,6222,55,1440,4122770,114338330164650⟩,
  ⟨6417,2980,6067,54,1434,4281941,111446741836218⟩] = true := by decide +kernel
private theorem rise13at30g12 : rapidRows 132102 30 13 195000000000000000 42 (132102*30) 4281941 [
  ⟨6511,2964,6137,54,1452,4281941,113464665537823⟩] = true := by decide +kernel
private theorem rise13at30g13 : rapidRows 132102 30 13 195000000000000000 43 (132102*30) 4281941 [
  ⟨6661,2939,6248,54,1440,4281941,116650869826769⟩] = true := by decide +kernel

theorem rise13at30 : Contact.RidgeGrid 132102 30 13 195000000000000000 := by
  refine split_ridge (l:=4281941) (by decide +kernel) ?_ (ts:=[
  ⟨6343,2791,5938,51,4289176,95413693292881⟩,
  ⟨6343,2791,5940,51,4296411,95493012589864⟩,
  ⟨6140,2824,5793,51,4310881,91909098083460⟩,
  ⟨6140,2824,5800,51,4339821,92183144397534⟩,
  ⟨6464,2973,6097,53,4368761,113638815710414⟩,
  ⟨6464,2973,6111,53,4426641,114283678335821⟩,
  ⟨6464,2973,6142,53,4542402,115717664619987⟩,
  ⟨6464,2973,6148,52,4658162,117198827297843⟩,
  ⟨6076,3038,5894,51,4889683,111461067845258⟩,
  ⟨6076,3038,5929,50,5121204,114401238249392⟩,
  ⟨5574,3121,5529,47,5352725,105248359777774⟩,
  ⟨5574,3121,5604,46,5815766,110279589541434⟩,
  ⟨5084,3203,5218,42,6278808,102749397393564⟩,
  ⟨5084,3203,5248,40,6741849,107681588020344⟩,
  ⟨4701,3267,5023,37,7667932,105287569387470⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise13at30g0 hj hj'
  · exact rapidRows_sound rise13at30g1 hj hj'
  · exact rapidRows_sound rise13at30g2 hj hj'
  · exact rapidRows_sound rise13at30g3 hj hj'
  · exact rapidRows_sound rise13at30g4 hj hj'
  · exact rapidRows_sound rise13at30g5 hj hj'
  · exact rapidRows_sound rise13at30g6 hj hj'
  · exact rapidRows_sound rise13at30g7 hj hj'
  · exact rapidRows_sound rise13at30g8 hj hj'
  · exact rapidRows_sound rise13at30g9 hj hj'
  · exact rapidRows_sound rise13at30g10 hj hj'
  · exact rapidRows_sound rise13at30g11 hj hj'
  · exact rapidRows_sound rise13at30g12 hj hj'
  · exact rapidRows_sound rise13at30g13 hj hj'
private theorem rise11at32g0 : rapidRows 132102 32 11 180000000000000000 32 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,692,4308467,202616504109560⟩] = true := by decide +kernel
private theorem rise11at32g1 : rapidRows 132102 32 11 180000000000000000 33 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,808,4308467,202571054314682⟩] = true := by decide +kernel
private theorem rise11at32g2 : rapidRows 132102 32 11 180000000000000000 34 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,925,4308467,202521787994863⟩] = true := by decide +kernel
private theorem rise11at32g3 : rapidRows 132102 32 11 180000000000000000 35 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,1041,4308467,202473267549482⟩] = true := by decide +kernel
private theorem rise11at32g4 : rapidRows 132102 32 11 180000000000000000 36 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,1158,4308467,202427988838986⟩] = true := by decide +kernel
private theorem rise11at32g5 : rapidRows 132102 32 11 180000000000000000 37 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,1274,4308467,202391064343833⟩] = true := by decide +kernel
private theorem rise11at32g6 : rapidRows 132102 32 11 180000000000000000 38 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,1391,4308467,202364690753963⟩] = true := by decide +kernel
private theorem rise11at32g7 : rapidRows 132102 32 11 180000000000000000 39 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,1507,4308467,202353491242278⟩] = true := by decide +kernel
private theorem rise11at32g8 : rapidRows 132102 32 11 180000000000000000 40 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,1624,4308467,202358805380791⟩] = true := by decide +kernel
private theorem rise11at32g9 : rapidRows 132102 32 11 180000000000000000 41 (132102*32) 4308467 [
  ⟨7297,3641,7117,70,1740,4308467,202383563668299⟩] = true := by decide +kernel
private theorem rise11at32g10 : rapidRows 132102 32 11 180000000000000000 42 (132102*32) 4308467 [
  ⟨7297,3641,7092,69,1784,4308467,202392747606647⟩] = true := by decide +kernel
private theorem rise11at32g11 : rapidRows 132102 32 11 180000000000000000 43 (132102*32) 4308467 [
  ⟨7297,3641,7092,69,1784,4308467,202497906539207⟩] = true := by decide +kernel

theorem rise11at32 : Contact.RidgeGrid 132102 32 11 180000000000000000 := by
  refine split_ridge (l:=4308467) (by decide +kernel) ?_ (ts:=[
  ⟨6096,2926,5913,57,4335342,91057593658684⟩,
  ⟨6096,3048,5967,58,4442845,100444599968357⟩,
  ⟨6096,3048,5974,57,4550348,101785187512878⟩,
  ⟨6096,3048,6009,57,4657851,103264028549395⟩,
  ⟨5410,2921,5372,51,4765354,76302505742801⟩,
  ⟨5410,2921,5373,50,4872857,77296636867200⟩,
  ⟨5997,3478,6035,57,4980360,137973235136178⟩,
  ⟨5997,3478,6040,56,5087863,139858065157158⟩,
  ⟨4198,2435,4245,39,5195366,33948096271896⟩,
  ⟨3523,2043,3559,32,5302869,17008916677073⟩,
  ⟨4478,2821,4558,41,5410372,53834648888608⟩,
  ⟨3918,2468,4014,36,5517875,31936279276561⟩,
  ⟨4967,3129,5097,45,5625378,83814315997330⟩,
  ⟨3288,2071,3365,29,5732881,16210698479883⟩,
  ⟨3288,2071,3383,29,5840384,16424839019626⟩,
  ⟨3918,2468,4033,34,5947886,33601458552508⟩,
  ⟨4478,2821,4639,39,6055389,58194317232790⟩,
  ⟨3288,2071,3401,28,6162892,17050862302415⟩,
  ⟨5409,4598,5823,51,6377898,246262482320467⟩,
  ⟨5409,4598,5893,50,6807909,256832390705365⟩,
  ⟨5409,4598,5936,46,7667932,277680493473759⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise11at32g0 hj hj'
  · exact rapidRows_sound rise11at32g1 hj hj'
  · exact rapidRows_sound rise11at32g2 hj hj'
  · exact rapidRows_sound rise11at32g3 hj hj'
  · exact rapidRows_sound rise11at32g4 hj hj'
  · exact rapidRows_sound rise11at32g5 hj hj'
  · exact rapidRows_sound rise11at32g6 hj hj'
  · exact rapidRows_sound rise11at32g7 hj hj'
  · exact rapidRows_sound rise11at32g8 hj hj'
  · exact rapidRows_sound rise11at32g9 hj hj'
  · exact rapidRows_sound rise11at32g10 hj hj'
  · exact rapidRows_sound rise11at32g11 hj hj'
end Pine71.Biv
end
end UnitMapleRidge1
end
end

section
section
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 30000

section UnitMapleRidge2
noncomputable section
namespace Pine71.Biv
private theorem rise14at26g0 : rapidRows 132102 26 14 180000000000000000 26 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95380698173882⟩,
  ⟨6714,2712,6012,52,1003,3509149,95481026209769⟩,
  ⟨6691,2717,6006,52,1005,3546164,95579818338452⟩,
  ⟨6669,2722,6001,52,1007,3583178,95717043866760⟩,
  ⟨6648,2727,5996,52,1009,3620193,95853864840756⟩,
  ⟨6857,2731,6162,52,530,3657208,103024217527799⟩,
  ⟨6835,2737,6157,52,531,3694223,103259853509965⟩,
  ⟨6813,2743,6151,52,532,3731237,103453316159604⟩] = true := by decide +kernel
private theorem rise14at26g1 : rapidRows 132102 26 14 180000000000000000 27 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95389787540938⟩,
  ⟨6714,2712,6012,52,1003,3509149,95490575466969⟩,
  ⟨6691,2717,6006,52,1005,3546164,95589844720532⟩,
  ⟨6669,2722,6001,52,1007,3583178,95727562046740⟩,
  ⟨6648,2727,5996,52,1009,3620193,95864839351748⟩,
  ⟨6626,2732,5991,52,1011,3657208,96000809664537⟩,
  ⟨6605,2737,5986,52,1013,3694223,96136401781318⟩,
  ⟨6813,2743,6151,52,532,3731237,103455437972154⟩] = true := by decide +kernel
private theorem rise14at26g2 : rapidRows 132102 26 14 180000000000000000 28 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95398914584248⟩,
  ⟨6714,2712,6012,52,1003,3509149,95500124724169⟩,
  ⟨6691,2717,6006,52,1005,3546164,95599871102612⟩,
  ⟨6905,2722,6176,52,653,3583178,102920684229514⟩,
  ⟨6881,2727,6169,52,636,3620193,103004489026528⟩,
  ⟨6857,2731,6162,52,618,3657208,103013040609212⟩,
  ⟨6835,2737,6157,52,601,3694223,103251826600145⟩,
  ⟨6813,2743,6151,52,584,3731237,103448513831073⟩] = true := by decide +kernel
private theorem rise14at26g3 : rapidRows 132102 26 14 180000000000000000 29 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95408041627558⟩,
  ⟨6714,2712,6012,52,1003,3509149,95509713077734⟩,
  ⟨6927,2716,6181,52,757,3546164,102666722007819⟩,
  ⟨6905,2722,6176,52,740,3583178,102905869644223⟩,
  ⟨6881,2727,6169,52,723,3620193,102989665519093⟩,
  ⟨6857,2731,6162,52,706,3657208,102998090304909⟩,
  ⟨6835,2737,6157,52,689,3694223,103236941756640⟩,
  ⟨6813,2743,6151,52,672,3731237,103433754441244⟩] = true := by decide +kernel
private theorem rise14at26g4 : rapidRows 132102 26 14 180000000000000000 30 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95417206464008⟩,
  ⟨6714,2712,6012,52,1003,3509149,95519301431299⟩,
  ⟨6691,2717,6006,52,1005,3546164,95620004970212⟩,
  ⟨6905,2722,6176,52,680,3583178,102922460163893⟩,
  ⟨6881,2727,6169,52,663,3620193,103005853714686⟩,
  ⟨6857,2731,6162,52,646,3657208,103014072920279⟩,
  ⟨6835,2737,6157,52,629,3694223,103252716932940⟩,
  ⟨6813,2743,6151,52,612,3731237,103449256384325⟩] = true := by decide +kernel
private theorem rise14at26g5 : rapidRows 132102 26 14 180000000000000000 31 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95426371300458⟩,
  ⟨6714,2712,6012,52,1003,3509149,95528929001034⟩,
  ⟨6691,2717,6006,52,1005,3546164,95630112578492⟩,
  ⟨6905,2722,6176,52,767,3583178,102908953784280⟩,
  ⟨6881,2727,6169,52,750,3620193,102992648585057⟩,
  ⟨6857,2731,6162,52,733,3657208,103000943144186⟩,
  ⟨6835,2737,6157,52,716,3694223,103239658045527⟩,
  ⟨6813,2743,6151,52,699,3731237,103436311533752⟩] = true := by decide +kernel
private theorem rise14at26g6 : rapidRows 132102 26 14 180000000000000000 32 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95435574047418⟩,
  ⟨6714,2712,6012,52,1003,3509149,95538556570769⟩,
  ⟨6691,2717,6006,52,1005,3546164,95640220186772⟩,
  ⟨6905,2722,6176,52,854,3583178,102894799640397⟩,
  ⟨6881,2727,6169,52,837,3620193,102978483282510⟩,
  ⟨6857,2731,6162,52,820,3657208,102986822324643⟩,
  ⟨6835,2737,6157,52,804,3694223,103225345777603⟩,
  ⟨6813,2743,6151,52,787,3731237,103422065832499⟩] = true := by decide +kernel
private theorem rise14at26g7 : rapidRows 132102 26 14 180000000000000000 33 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95444776794378⟩,
  ⟨6714,2712,6012,52,1003,3509149,95548223476969⟩,
  ⟨6691,2717,6006,52,1005,3546164,95650368592788⟩,
  ⟨6905,2722,6176,52,941,3583178,102880081782361⟩,
  ⟨6881,2727,6169,52,925,3620193,102963278474999⟩,
  ⟨6857,2731,6162,52,908,3657208,102971682133478⟩,
  ⟨6835,2737,6157,52,891,3694223,103210474806061⟩,
  ⟨6813,2743,6151,52,875,3731237,103407022088734⟩] = true := by decide +kernel
private theorem rise14at26g8 : rapidRows 132102 26 14 180000000000000000 34 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95454017569218⟩,
  ⟨6714,2712,6012,52,1003,3509149,95557890383169⟩,
  ⟨6691,2717,6006,52,1005,3546164,95660516998804⟩,
  ⟨6905,2722,6176,52,873,3583178,102904015484203⟩,
  ⟨6881,2727,6169,52,1012,3620193,102947790078823⟩,
  ⟨6857,2731,6162,52,995,3657208,102956150512639⟩,
  ⟨6835,2737,6157,52,979,3694223,103194662685055⟩,
  ⟨6813,2743,6151,52,963,3731237,103391321401359⟩] = true := by decide +kernel
private theorem rise14at26g9 : rapidRows 132102 26 14 180000000000000000 35 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95463258344058⟩,
  ⟨6714,2712,6012,52,1003,3509149,95567596746129⟩,
  ⟨6691,2717,6006,52,1005,3546164,95670706325812⟩,
  ⟨6905,2722,6176,52,960,3583178,102892115072423⟩,
  ⟨6881,2727,6169,52,1099,3620193,102932226588287⟩,
  ⟨6857,2731,6162,52,1083,3657208,102940210243636⟩,
  ⟨6835,2737,6157,52,1066,3694223,103178913379865⟩,
  ⟨6813,2743,6151,52,1050,3731237,103375489452052⟩] = true := by decide +kernel
private theorem rise14at26g10 : rapidRows 132102 26 14 180000000000000000 36 (132102*26) 3731237 [
  ⟨6737,2707,6018,52,1002,3472134,95472537264633⟩,
  ⟨6951,2710,6188,52,1079,3509149,102485312529751⟩,
  ⟨6927,2716,6181,52,1218,3546164,102599326068135⟩,
  ⟨6905,2722,6176,52,1203,3583178,102836606472723⟩,
  ⟨6881,2727,6169,52,1187,3620193,102917519675843⟩,
  ⟨6857,2731,6162,52,1170,3657208,102924907218999⟩,
  ⟨6835,2737,6157,52,1154,3694223,103163214349815⟩,
  ⟨6813,2743,6151,52,1138,3731237,103359689050381⟩] = true := by decide +kernel
private theorem rise14at26g11 : rapidRows 132102 26 14 180000000000000000 37 (132102*26) 3731237 [
  ⟨6975,2705,6205,52,1325,3509149,102754865832780⟩,
  ⟨6927,2716,6192,52,1305,3583178,103033879276518⟩,
  ⟨6881,2727,6180,52,1274,3657208,103354240401868⟩,
  ⟨6835,2737,6157,52,1242,3694223,103148312677975⟩,
  ⟨6813,2743,6151,52,1226,3731237,103344702935436⟩] = true := by decide +kernel
private theorem rise14at26g12 : rapidRows 132102 26 14 180000000000000000 38 (132102*26) 3731237 [
  ⟨6975,2705,6227,52,1325,3583178,103663963654125⟩,
  ⟨6881,2727,6180,52,1336,3657208,103351656085832⟩,
  ⟨6835,2737,6168,52,1329,3731237,103587614255304⟩] = true := by decide +kernel
private theorem rise14at26g13 : rapidRows 132102 26 14 180000000000000000 39 (132102*26) 3731237 [
  ⟨6975,2705,6227,52,1325,3583178,103680266777325⟩,
  ⟨6881,2727,6202,52,1336,3731237,104273045945617⟩] = true := by decide +kernel
private theorem rise14at26g14 : rapidRows 132102 26 14 180000000000000000 40 (132102*26) 3731237 [
  ⟨6975,2705,6227,52,1325,3583178,103696628282485⟩,
  ⟨6881,2727,6202,52,1336,3731237,104292598913857⟩] = true := by decide +kernel

theorem rise14at26 : Contact.RidgeGrid 132102 26 14 180000000000000000 := by
  refine split_ridge (l:=3731237) (by decide +kernel) ?_ (ts:=[
  ⟨6299,2646,5706,49,3734848,82169013879154⟩,
  ⟨6299,2646,5707,49,3738459,82204457929151⟩,
  ⟨6299,2646,5709,49,3752904,82275368700051⟩,
  ⟨6299,2646,5716,49,3781793,82523794322161⟩,
  ⟨6299,2646,5724,49,3810683,82808162113284⟩,
  ⟨6299,2646,5732,49,3839572,83093183060023⟩,
  ⟨6299,2646,5740,49,3868461,83379456693647⟩,
  ⟨6631,2785,6037,51,3897350,102701297847012⟩,
  ⟨6631,2785,6046,51,3926240,103078175203612⟩,
  ⟨6631,2785,6054,51,3955129,103413741905344⟩,
  ⟨6631,2785,6068,51,4012908,104002260151329⟩,
  ⟨6631,2785,6085,51,4070687,104719068940820⟩,
  ⟨6631,2785,6076,50,4128465,105316377805227⟩,
  ⟨6631,2785,6093,50,4186244,106042695577096⟩,
  ⟨6246,2873,5824,50,4244023,100876428228851⟩,
  ⟨6246,2873,5852,50,4359580,102076567426535⟩,
  ⟨6246,2873,5857,49,4475138,103354387334729⟩,
  ⟨6246,2873,5890,49,4590695,104791852782605⟩,
  ⟨6246,2873,5893,48,4706253,106066460285693⟩,
  ⟨6246,2873,5925,48,4821810,107490128035889⟩,
  ⟨5902,2951,5694,47,5052925,103918104430075⟩,
  ⟨5902,2951,5724,46,5284040,106566530317486⟩,
  ⟨5454,3054,5432,44,5746270,102693527200796⟩,
  ⟨5010,3156,5111,41,6208500,98028522979386⟩,
  ⟨4656,3236,4921,38,7132960,97820739470242⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at26g0 hj hj'
  · exact rapidRows_sound rise14at26g1 hj hj'
  · exact rapidRows_sound rise14at26g2 hj hj'
  · exact rapidRows_sound rise14at26g3 hj hj'
  · exact rapidRows_sound rise14at26g4 hj hj'
  · exact rapidRows_sound rise14at26g5 hj hj'
  · exact rapidRows_sound rise14at26g6 hj hj'
  · exact rapidRows_sound rise14at26g7 hj hj'
  · exact rapidRows_sound rise14at26g8 hj hj'
  · exact rapidRows_sound rise14at26g9 hj hj'
  · exact rapidRows_sound rise14at26g10 hj hj'
  · exact rapidRows_sound rise14at26g11 hj hj'
  · exact rapidRows_sound rise14at26g12 hj hj'
  · exact rapidRows_sound rise14at26g13 hj hj'
  · exact rapidRows_sound rise14at26g14 hj hj'
private theorem rise14at30g0 : rapidRows 132102 30 14 180000000000000000 30 (132102*30) 4202475 [
  ⟨5746,2435,5277,44,477,4083037,60284257864584⟩,
  ⟨5683,2447,5261,44,475,4202475,60417025112177⟩] = true := by decide +kernel
private theorem rise14at30g1 : rapidRows 132102 30 14 180000000000000000 31 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,555,4202475,61120489150325⟩] = true := by decide +kernel
private theorem rise14at30g2 : rapidRows 132102 30 14 180000000000000000 32 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,633,4202475,61108512797173⟩] = true := by decide +kernel
private theorem rise14at30g3 : rapidRows 132102 30 14 180000000000000000 33 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,580,4202475,61121285255486⟩] = true := by decide +kernel
private theorem rise14at30g4 : rapidRows 132102 30 14 180000000000000000 34 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,657,4202475,61110915028366⟩] = true := by decide +kernel
private theorem rise14at30g5 : rapidRows 132102 30 14 180000000000000000 35 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,735,4202475,61099857844534⟩] = true := by decide +kernel
private theorem rise14at30g6 : rapidRows 132102 30 14 180000000000000000 36 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,813,4202475,61088689531488⟩] = true := by decide +kernel
private theorem rise14at30g7 : rapidRows 132102 30 14 180000000000000000 37 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,891,4202475,61077723627663⟩] = true := by decide +kernel
private theorem rise14at30g8 : rapidRows 132102 30 14 180000000000000000 38 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,969,4202475,61067207098832⟩] = true := by decide +kernel
private theorem rise14at30g9 : rapidRows 132102 30 14 180000000000000000 39 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,1047,4202475,61057282879683⟩] = true := by decide +kernel
private theorem rise14at30g10 : rapidRows 132102 30 14 180000000000000000 40 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,1125,4202475,61048420374468⟩] = true := by decide +kernel
private theorem rise14at30g11 : rapidRows 132102 30 14 180000000000000000 41 (132102*30) 4202475 [
  ⟨5746,2435,5307,44,1193,4202475,61043722039537⟩] = true := by decide +kernel
private theorem rise14at30g12 : rapidRows 132102 30 14 180000000000000000 42 (132102*30) 4202475 [
  ⟨5675,2326,5207,42,1140,4202475,54323454795449⟩] = true := by decide +kernel
private theorem rise14at30g13 : rapidRows 132102 30 14 180000000000000000 43 (132102*30) 4202475 [
  ⟨5675,2326,5207,42,1140,4202475,54334488837897⟩] = true := by decide +kernel
private theorem rise14at30g14 : rapidRows 132102 30 14 180000000000000000 44 (132102*30) 4202475 [
  ⟨5881,2410,5384,43,1181,4202475,62683796866363⟩] = true := by decide +kernel

theorem rise14at30 : Contact.RidgeGrid 132102 30 14 180000000000000000 := by
  refine split_ridge (l:=4202475) (by decide +kernel) ?_ (ts:=[
  ⟨5320,2341,4919,41,4206266,48429013357504⟩,
  ⟨5320,2341,4921,41,4221433,48477592984407⟩,
  ⟨5599,2464,5179,43,4236600,59610316123015⟩,
  ⟨5599,2464,5185,43,4266933,59780583752731⟩,
  ⟨5599,2464,5198,43,4327599,60150305079893⟩,
  ⟨5599,2464,5224,43,4448932,60893239522311⟩,
  ⟨5427,2496,5098,42,4570265,59535033079116⟩,
  ⟨5427,2496,5127,42,4691598,60374188989674⟩,
  ⟨5427,2496,5126,41,4812931,61121275996391⟩,
  ⟨5427,2496,5154,41,4934264,61945706556209⟩,
  ⟨5110,2555,4938,40,5176930,59180643304814⟩,
  ⟨5110,2555,4960,39,5419596,60710817698392⟩,
  ⟨4700,2632,4683,37,5904928,57566257185562⟩,
  ⟨4297,2707,4376,34,6390260,54048631405399⟩,
  ⟨4297,2707,4429,33,6875592,56761675264406⟩,
  ⟨3980,2766,4222,30,7846256,55739302788115⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at30g0 hj hj'
  · exact rapidRows_sound rise14at30g1 hj hj'
  · exact rapidRows_sound rise14at30g2 hj hj'
  · exact rapidRows_sound rise14at30g3 hj hj'
  · exact rapidRows_sound rise14at30g4 hj hj'
  · exact rapidRows_sound rise14at30g5 hj hj'
  · exact rapidRows_sound rise14at30g6 hj hj'
  · exact rapidRows_sound rise14at30g7 hj hj'
  · exact rapidRows_sound rise14at30g8 hj hj'
  · exact rapidRows_sound rise14at30g9 hj hj'
  · exact rapidRows_sound rise14at30g10 hj hj'
  · exact rapidRows_sound rise14at30g11 hj hj'
  · exact rapidRows_sound rise14at30g12 hj hj'
  · exact rapidRows_sound rise14at30g13 hj hj'
  · exact rapidRows_sound rise14at30g14 hj hj'
private theorem rise12at32g0 : rapidRows 132102 32 12 180000000000000000 32 (132102*32) 4390386 [
  ⟨7124,3403,6872,64,776,4390386,175969479181445⟩] = true := by decide +kernel
private theorem rise12at32g1 : rapidRows 132102 32 12 180000000000000000 33 (132102*32) 4390386 [
  ⟨6976,3423,6762,64,890,4390386,171015285656330⟩] = true := by decide +kernel
private theorem rise12at32g2 : rapidRows 132102 32 12 180000000000000000 34 (132102*32) 4390386 [
  ⟨6976,3423,6762,64,1000,4390386,170961361559620⟩] = true := by decide +kernel
private theorem rise12at32g3 : rapidRows 132102 32 12 180000000000000000 35 (132102*32) 4390386 [
  ⟨6976,3423,6762,64,924,4390386,171031624471920⟩] = true := by decide +kernel
private theorem rise12at32g4 : rapidRows 132102 32 12 180000000000000000 36 (132102*32) 4390386 [
  ⟨6976,3423,6762,64,1034,4390386,170988889030652⟩] = true := by decide +kernel
private theorem rise12at32g5 : rapidRows 132102 32 12 180000000000000000 37 (132102*32) 4390386 [
  ⟨6976,3423,6762,64,1143,4390386,170949951296564⟩] = true := by decide +kernel
private theorem rise12at32g6 : rapidRows 132102 32 12 180000000000000000 38 (132102*32) 4390386 [
  ⟨6976,3423,6762,64,1253,4390386,170916369741320⟩] = true := by decide +kernel
private theorem rise12at32g7 : rapidRows 132102 32 12 180000000000000000 39 (132102*32) 4390386 [
  ⟨6976,3423,6762,64,1362,4390386,170891969051838⟩] = true := by decide +kernel
private theorem rise12at32g8 : rapidRows 132102 32 12 180000000000000000 40 (132102*32) 4390386 [
  ⟨6976,3423,6737,63,1472,4390386,170814937231430⟩] = true := by decide +kernel
private theorem rise12at32g9 : rapidRows 132102 32 12 180000000000000000 41 (132102*32) 4390386 [
  ⟨6976,3423,6737,63,1581,4390386,170813398499586⟩] = true := by decide +kernel
private theorem rise12at32g10 : rapidRows 132102 32 12 180000000000000000 42 (132102*32) 4390386 [
  ⟨6976,3423,6737,63,1677,4390386,170832446895296⟩] = true := by decide +kernel
private theorem rise12at32g11 : rapidRows 132102 32 12 180000000000000000 43 (132102*32) 4390386 [
  ⟨6976,3423,6712,62,1677,4390386,170860400234024⟩] = true := by decide +kernel
private theorem rise12at32g12 : rapidRows 132102 32 12 180000000000000000 44 (132102*32) 4390386 [
  ⟨6976,3423,6712,62,1677,4390386,170936214231104⟩] = true := by decide +kernel

theorem rise12at32 : Contact.RidgeGrid 132102 32 12 180000000000000000 := by
  refine split_ridge (l:=4390386) (by decide +kernel) ?_ (ts:=[
  ⟨6384,2937,6099,55,4397453,104915605686961⟩,
  ⟨6177,2965,5926,54,4425722,100645504315958⟩,
  ⟨6177,2965,5935,54,4453991,101023574408136⟩,
  ⟨6177,2965,5963,54,4567067,102204030446212⟩,
  ⟨6177,2965,5998,54,4680142,103691633135086⟩,
  ⟨5501,2750,5367,48,4793218,71871603678109⟩,
  ⟨4882,2441,4772,42,4906293,45143937950932⟩,
  ⟨5176,2795,5129,46,5019369,68058345734190⟩,
  ⟨5709,3597,5754,53,5132444,141546019303005⟩,
  ⟨5709,3597,5836,52,5584746,148385822445932⟩,
  ⟨5709,3597,5896,50,6037048,156156684413972⟩,
  ⟨5262,3657,5644,46,6941652,152367184945853⟩,
  ⟨5262,3657,5694,42,7846256,165946198471803⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise12at32g0 hj hj'
  · exact rapidRows_sound rise12at32g1 hj hj'
  · exact rapidRows_sound rise12at32g2 hj hj'
  · exact rapidRows_sound rise12at32g3 hj hj'
  · exact rapidRows_sound rise12at32g4 hj hj'
  · exact rapidRows_sound rise12at32g5 hj hj'
  · exact rapidRows_sound rise12at32g6 hj hj'
  · exact rapidRows_sound rise12at32g7 hj hj'
  · exact rapidRows_sound rise12at32g8 hj hj'
  · exact rapidRows_sound rise12at32g9 hj hj'
  · exact rapidRows_sound rise12at32g10 hj hj'
  · exact rapidRows_sound rise12at32g11 hj hj'
  · exact rapidRows_sound rise12at32g12 hj hj'
end Pine71.Biv
end
end UnitMapleRidge2

section UnitMapleRidge3
noncomputable section
namespace Pine71.Biv
private theorem rise14at27g0 : rapidRows 132102 27 14 180000000000000000 27 (132102*27) 3878026 [
  ⟨6409,2633,5773,50,974,3606088,82865284573966⟩,
  ⟨6386,2638,5767,50,976,3644936,82950974116092⟩,
  ⟨6588,2643,5928,50,513,3683785,89288007587038⟩,
  ⟨6565,2649,5922,50,514,3722633,89460867079043⟩,
  ⟨6542,2654,5916,50,515,3761482,89566168357460⟩,
  ⟨6519,2659,5910,50,516,3800330,89670526905661⟩,
  ⟨6268,2570,5702,48,499,3878026,78119476380981⟩] = true := by decide +kernel
private theorem rise14at27g1 : rapidRows 132102 27 14 180000000000000000 28 (132102*27) 3878026 [
  ⟨6636,2633,5941,50,600,3606088,89097588233148⟩,
  ⟨6612,2638,5935,50,583,3644936,89208398315598⟩,
  ⟨6588,2643,5928,50,565,3683785,89281511137352⟩,
  ⟨6565,2649,5922,50,548,3722633,89457261942535⟩,
  ⟨6542,2654,5916,50,530,3761482,89565671378343⟩,
  ⟨6519,2659,5910,50,516,3800330,89672512501273⟩,
  ⟨6268,2570,5702,48,499,3878026,78121281199815⟩] = true := by decide +kernel
private theorem rise14at27g2 : rapidRows 132102 27 14 180000000000000000 29 (132102*27) 3878026 [
  ⟨6636,2633,5952,50,685,3644936,89490054391432⟩,
  ⟨6588,2643,5939,50,650,3722633,89675805770070⟩,
  ⟨6542,2654,5927,50,615,3800330,89962337572883⟩,
  ⟨6268,2570,5702,48,559,3878026,78113641993860⟩] = true := by decide +kernel
private theorem rise14at27g3 : rapidRows 132102 27 14 180000000000000000 30 (132102*27) 3878026 [
  ⟨6636,2633,5952,50,769,3644936,89475754572532⟩,
  ⟨6588,2643,5939,50,734,3722633,89661367187634⟩,
  ⟨6542,2654,5927,50,700,3800330,89947725936633⟩,
  ⟨6496,2664,5915,50,665,3878026,90164058134529⟩] = true := by decide +kernel
private theorem rise14at27g4 : rapidRows 132102 27 14 180000000000000000 31 (132102*27) 3878026 [
  ⟨6636,2633,5941,50,711,3606088,89086656074067⟩,
  ⟨6612,2638,5935,50,694,3644936,89197315584294⟩,
  ⟨6588,2643,5939,50,676,3722633,89677786512831⟩,
  ⟨6542,2654,5927,50,642,3800330,89963780774025⟩,
  ⟨6268,2570,5702,48,585,3878026,78114567663199⟩] = true := by decide +kernel
private theorem rise14at27g5 : rapidRows 132102 27 14 180000000000000000 32 (132102*27) 3878026 [
  ⟨6636,2633,5952,50,795,3644936,89479768733571⟩,
  ⟨6588,2643,5939,50,761,3722633,89664936228523⟩,
  ⟨6542,2654,5927,50,727,3800330,89950963422953⟩,
  ⟨6268,2570,5702,48,667,3878026,78103679431904⟩] = true := by decide +kernel
private theorem rise14at27g6 : rapidRows 132102 27 14 180000000000000000 33 (132102*27) 3878026 [
  ⟨6636,2633,5941,50,879,3606088,89061465194371⟩,
  ⟨6612,2638,5935,50,862,3644936,89171941588710⟩,
  ⟨6588,2643,5939,50,845,3722633,89651738193225⟩,
  ⟨6542,2654,5927,50,812,3800330,89937492102311⟩,
  ⟨6496,2664,5915,50,777,3878026,90153526589946⟩] = true := by decide +kernel
private theorem rise14at27g7 : rapidRows 132102 27 14 180000000000000000 34 (132102*27) 3878026 [
  ⟨6636,2633,5941,50,964,3606088,89048052204507⟩,
  ⟨6612,2638,5935,50,947,3644936,89158426862195⟩,
  ⟨6588,2643,5939,50,930,3722633,89637987277986⟩,
  ⟨6542,2654,5927,50,896,3800330,89923958096383⟩,
  ⟨6496,2664,5915,50,862,3878026,90139806041676⟩] = true := by decide +kernel
private theorem rise14at27g8 : rapidRows 132102 27 14 180000000000000000 35 (132102*27) 3878026 [
  ⟨6636,2633,5952,50,898,3644936,89475509959989⟩,
  ⟨6588,2643,5939,50,1015,3722633,89624109525433⟩,
  ⟨6542,2654,5927,50,981,3800330,89910046002973⟩,
  ⟨6268,2570,5702,48,914,3878026,78068083468030⟩] = true := by decide +kernel
private theorem rise14at27g9 : rapidRows 132102 27 14 180000000000000000 36 (132102*27) 3878026 [
  ⟨6636,2633,5952,50,1132,3644936,89426558586522⟩,
  ⟨6588,2643,5939,50,1099,3722633,89610800370409⟩,
  ⟨6542,2654,5927,50,915,3800330,89935634505985⟩,
  ⟨6268,2570,5702,48,996,3878026,78056230761070⟩] = true := by decide +kernel
private theorem rise14at27g10 : rapidRows 132102 27 14 180000000000000000 37 (132102*27) 3878026 [
  ⟨6636,2633,5952,50,1216,3644936,89414102337739⟩,
  ⟨6588,2643,5939,50,1184,3722633,89597896325406⟩,
  ⟨6542,2654,5927,50,1151,3800330,89883227027003⟩,
  ⟨6268,2570,5702,48,932,3878026,78081138283446⟩] = true := by decide +kernel
private theorem rise14at27g11 : rapidRows 132102 27 14 180000000000000000 38 (132102*27) 3878026 [
  ⟨6636,2633,5975,50,1140,3722633,90296618910263⟩,
  ⟨6542,2654,5927,50,1236,3800330,89871425114391⟩,
  ⟨6268,2570,5702,48,1161,3878026,78034235507571⟩] = true := by decide +kernel
private theorem rise14at27g12 : rapidRows 132102 27 14 180000000000000000 39 (132102*27) 3878026 [
  ⟨6636,2633,5975,50,1290,3722633,90270105846424⟩,
  ⟨6312,2561,5735,48,1109,3878026,78638412356117⟩] = true := by decide +kernel
private theorem rise14at27g13 : rapidRows 132102 27 14 180000000000000000 40 (132102*27) 3878026 [
  ⟨6636,2633,5975,50,1290,3722633,90285551850900⟩,
  ⟨6542,2654,5928,49,1300,3878026,90724116672246⟩] = true := by decide +kernel
private theorem rise14at27g14 : rapidRows 132102 27 14 180000000000000000 41 (132102*27) 3878026 [
  ⟨6636,2633,5997,49,1290,3878026,91915879178531⟩] = true := by decide +kernel

theorem rise14at27 : Contact.RidgeGrid 132102 27 14 180000000000000000 := by
  refine split_ridge (l:=3878026) (by decide +kernel) ?_ (ts:=[
  ⟨6397,2687,5819,49,3881682,88937122764657⟩,
  ⟨6397,2687,5820,49,3888994,88974709355037⟩,
  ⟨6397,2687,5823,49,3903619,89087515945944⟩,
  ⟨6397,2687,5827,49,3918244,89238033936224⟩,
  ⟨6397,2687,5834,49,3947495,89501740516408⟩,
  ⟨6397,2687,5842,49,3976745,89804362972172⟩,
  ⟨6397,2687,5850,49,4005995,90107741367028⟩,
  ⟨6397,2687,5858,49,4035245,90411616565004⟩,
  ⟨6203,2729,5728,49,4093746,88194534069632⟩,
  ⟨5396,2374,4981,42,4152247,50769918865393⟩,
  ⟨6397,2687,5879,48,4210748,92106992108747⟩,
  ⟨6018,2768,5614,48,4269248,87174760763115⟩,
  ⟨4962,2183,4611,38,4386250,37173563811816⟩,
  ⟨6018,2768,5645,47,4503251,89324537801765⟩,
  ⟨6018,2768,5677,47,4620253,90575907767457⟩,
  ⟨6018,2768,5679,46,4737254,91692756675483⟩,
  ⟨6018,2768,5732,46,4971257,93810710652616⟩,
  ⟨5682,2841,5514,45,5205260,90839672314964⟩,
  ⟨5243,2936,5185,43,5439262,85343678000562⟩,
  ⟨5243,2936,5250,42,5907268,89261562951984⟩,
  ⟨4810,3030,4931,39,6375273,84810300785404⟩,
  ⟨4467,3105,4738,36,7311284,84361843913934⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at27g0 hj hj'
  · exact rapidRows_sound rise14at27g1 hj hj'
  · exact rapidRows_sound rise14at27g2 hj hj'
  · exact rapidRows_sound rise14at27g3 hj hj'
  · exact rapidRows_sound rise14at27g4 hj hj'
  · exact rapidRows_sound rise14at27g5 hj hj'
  · exact rapidRows_sound rise14at27g6 hj hj'
  · exact rapidRows_sound rise14at27g7 hj hj'
  · exact rapidRows_sound rise14at27g8 hj hj'
  · exact rapidRows_sound rise14at27g9 hj hj'
  · exact rapidRows_sound rise14at27g10 hj hj'
  · exact rapidRows_sound rise14at27g11 hj hj'
  · exact rapidRows_sound rise14at27g12 hj hj'
  · exact rapidRows_sound rise14at27g13 hj hj'
  · exact rapidRows_sound rise14at27g14 hj hj'
private theorem rise10at31g0 : rapidRows 132102 31 10 180000000000000000 31 (132102*31) 4127122 [
  ⟨7310,3648,7172,75,751,4127122,191684001330831⟩] = true := by decide +kernel
private theorem rise10at31g1 : rapidRows 132102 31 10 180000000000000000 32 (132102*31) 4127122 [
  ⟨7310,3648,7172,75,868,4127122,191639996350124⟩] = true := by decide +kernel
private theorem rise10at31g2 : rapidRows 132102 31 10 180000000000000000 33 (132102*31) 4127122 [
  ⟨7310,3648,7172,75,985,4127122,191595645316404⟩] = true := by decide +kernel
private theorem rise10at31g3 : rapidRows 132102 31 10 180000000000000000 34 (132102*31) 4127122 [
  ⟨7310,3648,7172,75,1102,4127122,191554812831257⟩] = true := by decide +kernel
private theorem rise10at31g4 : rapidRows 132102 31 10 180000000000000000 35 (132102*31) 4127122 [
  ⟨7310,3648,7172,75,1218,4127122,191522085431723⟩] = true := by decide +kernel
private theorem rise10at31g5 : rapidRows 132102 31 10 180000000000000000 36 (132102*31) 4127122 [
  ⟨7310,3648,7172,75,1335,4127122,191500194887557⟩] = true := by decide +kernel
private theorem rise10at31g6 : rapidRows 132102 31 10 180000000000000000 37 (132102*31) 4127122 [
  ⟨7310,3648,7148,74,1452,4127122,191440698763805⟩] = true := by decide +kernel
private theorem rise10at31g7 : rapidRows 132102 31 10 180000000000000000 38 (132102*31) 4127122 [
  ⟨7310,3648,7148,74,1569,4127122,191442839263151⟩] = true := by decide +kernel
private theorem rise10at31g8 : rapidRows 132102 31 10 180000000000000000 39 (132102*31) 4127122 [
  ⟨7310,3648,7148,74,1685,4127122,191471690957756⟩] = true := by decide +kernel
private theorem rise10at31g9 : rapidRows 132102 31 10 180000000000000000 40 (132102*31) 4127122 [
  ⟨7310,3648,7148,74,1788,4127122,191530888556684⟩] = true := by decide +kernel
private theorem rise10at31g10 : rapidRows 132102 31 10 180000000000000000 41 (132102*31) 4127122 [
  ⟨7310,3648,7148,74,1788,4127122,191637232368079⟩] = true := by decide +kernel

theorem rise10at31 : Contact.RidgeGrid 132102 31 10 180000000000000000 := by
  refine split_ridge (l:=4127122) (by decide +kernel) ?_ (ts:=[
  ⟨6096,3048,5986,62,4133402,93744486180559⟩,
  ⟨6096,3048,5986,62,4145963,93744486180559⟩,
  ⟨6096,3048,5986,62,4196206,93744486180559⟩,
  ⟨6096,3048,6017,62,4296692,94956118940071⟩,
  ⟨4877,2634,4848,50,4397179,46342485044698⟩,
  ⟨6096,3292,6083,62,4497665,114913914248719⟩,
  ⟨4877,2829,4903,50,4598152,55487484626933⟩,
  ⟨4877,2829,4903,49,4698638,56225551826308⟩,
  ⟨4877,2829,4931,49,4799125,57028920672567⟩,
  ⟨4877,2829,4930,48,4899611,57782481474978⟩,
  ⟨5410,3408,5550,55,5000098,106047818630732⟩,
  ⟨4267,2688,4360,42,5100584,41467996045935⟩,
  ⟨4267,2688,4384,42,5201071,42036343888693⟩,
  ⟨5410,3408,5582,53,5301557,110318096038290⟩,
  ⟨3581,2256,3680,34,5402044,21355116849362⟩,
  ⟨3581,2256,3700,34,5502530,21643207595150⟩,
  ⟨4267,2688,4415,40,5603016,44244268016412⟩,
  ⟨3581,2256,3706,33,5703502,22189818471404⟩,
  ⟨3581,2256,3725,33,5803989,22471149810717⟩,
  ⟨3581,2507,3778,34,5904475,28622489447933⟩,
  ⟨4267,2987,4507,40,6004962,58488838745145⟩,
  ⟨4877,3414,5152,45,6105448,101118670566529⟩,
  ⟨4877,3414,5178,45,6205935,102359031572227⟩,
  ⟨5410,3787,5739,49,6306421,156904111290569⟩,
  ⟨5410,3787,5767,49,6406907,158770146606178⟩,
  ⟨4267,2987,4547,38,6507393,62032058089478⟩,
  ⟨4877,3414,5205,43,6607880,107182751975232⟩,
  ⟨4877,3414,5230,43,6708366,108432773067955⟩,
  ⟨4877,3414,5215,42,6808853,109582820167319⟩,
  ⟨4877,3609,5279,43,6909339,125176595816483⟩,
  ⟨5410,4003,5855,47,7009826,191715204311935⟩,
  ⟨5410,4003,5882,47,7110312,193832515004289⟩,
  ⟨5410,4003,5868,46,7210798,195893275344439⟩,
  ⟨5410,4003,5894,46,7311284,197980756003669⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise10at31g0 hj hj'
  · exact rapidRows_sound rise10at31g1 hj hj'
  · exact rapidRows_sound rise10at31g2 hj hj'
  · exact rapidRows_sound rise10at31g3 hj hj'
  · exact rapidRows_sound rise10at31g4 hj hj'
  · exact rapidRows_sound rise10at31g5 hj hj'
  · exact rapidRows_sound rise10at31g6 hj hj'
  · exact rapidRows_sound rise10at31g7 hj hj'
  · exact rapidRows_sound rise10at31g8 hj hj'
  · exact rapidRows_sound rise10at31g9 hj hj'
  · exact rapidRows_sound rise10at31g10 hj hj'
private theorem rise13at32g0 : rapidRows 132102 32 13 195000000000000000 32 (132102*32) 4402105 [
  ⟨6069,2787,5770,51,591,4402105,88543067657144⟩] = true := by decide +kernel
private theorem rise13at32g1 : rapidRows 132102 32 13 195000000000000000 33 (132102*32) 4402105 [
  ⟨6069,2787,5770,51,680,4402105,88522224119991⟩] = true := by decide +kernel
private theorem rise13at32g2 : rapidRows 132102 32 13 195000000000000000 34 (132102*32) 4402105 [
  ⟨6069,2787,5770,51,619,4402105,88544357183631⟩] = true := by decide +kernel
private theorem rise13at32g3 : rapidRows 132102 32 13 195000000000000000 35 (132102*32) 4402105 [
  ⟨6069,2787,5770,51,708,4402105,88526206947553⟩] = true := by decide +kernel
private theorem rise13at32g4 : rapidRows 132102 32 13 195000000000000000 36 (132102*32) 4402105 [
  ⟨6069,2787,5770,51,797,4402105,88507293995766⟩] = true := by decide +kernel
private theorem rise13at32g5 : rapidRows 132102 32 13 195000000000000000 37 (132102*32) 4402105 [
  ⟨6069,2787,5770,51,886,4402105,88488613174493⟩] = true := by decide +kernel
private theorem rise13at32g6 : rapidRows 132102 32 13 195000000000000000 38 (132102*32) 4402105 [
  ⟨6069,2787,5770,51,975,4402105,88471191346184⟩] = true := by decide +kernel
private theorem rise13at32g7 : rapidRows 132102 32 13 195000000000000000 39 (132102*32) 4402105 [
  ⟨6069,2787,5770,51,1065,4402105,88455567335763⟩] = true := by decide +kernel
private theorem rise13at32g8 : rapidRows 132102 32 13 195000000000000000 40 (132102*32) 4402105 [
  ⟨6069,2787,5745,50,1154,4402105,88408824838677⟩] = true := by decide +kernel
private theorem rise13at32g9 : rapidRows 132102 32 13 195000000000000000 41 (132102*32) 4402105 [
  ⟨6069,2787,5745,50,1243,4402105,88396632058351⟩] = true := by decide +kernel
private theorem rise13at32g10 : rapidRows 132102 32 13 195000000000000000 42 (132102*32) 4402105 [
  ⟨6069,2787,5745,50,1332,4402105,88391074041549⟩] = true := by decide +kernel
private theorem rise13at32g11 : rapidRows 132102 32 13 195000000000000000 43 (132102*32) 4402105 [
  ⟨6069,2787,5745,50,1366,4402105,88409442291431⟩] = true := by decide +kernel
private theorem rise13at32g12 : rapidRows 132102 32 13 195000000000000000 44 (132102*32) 4402105 [
  ⟨6069,2787,5745,50,1366,4402105,88440448430567⟩] = true := by decide +kernel
private theorem rise13at32g13 : rapidRows 132102 32 13 195000000000000000 45 (132102*32) 4402105 [
  ⟨6069,2787,5745,50,1366,4402105,88471549100615⟩] = true := by decide +kernel

theorem rise13at32 : Contact.RidgeGrid 132102 32 13 195000000000000000 := by
  refine split_ridge (l:=4402105) (by decide +kernel) ?_ (ts:=[
  ⟨6064,2789,5741,50,4405812,88542793787067⟩,
  ⟨6064,2789,5744,50,4420643,88657282265762⟩,
  ⟨6064,2789,5748,50,4435474,88810043485874⟩,
  ⟨6064,2789,5755,50,4465136,89077677723166⟩,
  ⟨5761,2650,5480,47,4583784,73384637040782⟩,
  ⟨6064,2789,5788,49,4702432,91328829263447⟩,
  ⟨5693,2846,5545,48,4939729,86520226148778⟩,
  ⟨5693,2846,5577,47,5177025,88821799428798⟩,
  ⟨5214,2920,5238,44,5651618,83166593129925⟩,
  ⟨4748,2991,4868,40,6126210,77002193845642⟩,
  ⟨4748,2991,4979,38,7075395,84181508192377⟩,
  ⟨4384,3047,4731,34,8024580,82513460745977⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise13at32g0 hj hj'
  · exact rapidRows_sound rise13at32g1 hj hj'
  · exact rapidRows_sound rise13at32g2 hj hj'
  · exact rapidRows_sound rise13at32g3 hj hj'
  · exact rapidRows_sound rise13at32g4 hj hj'
  · exact rapidRows_sound rise13at32g5 hj hj'
  · exact rapidRows_sound rise13at32g6 hj hj'
  · exact rapidRows_sound rise13at32g7 hj hj'
  · exact rapidRows_sound rise13at32g8 hj hj'
  · exact rapidRows_sound rise13at32g9 hj hj'
  · exact rapidRows_sound rise13at32g10 hj hj'
  · exact rapidRows_sound rise13at32g11 hj hj'
  · exact rapidRows_sound rise13at32g12 hj hj'
  · exact rapidRows_sound rise13at32g13 hj hj'
end Pine71.Biv
end
end UnitMapleRidge3

section UnitMapleRidge4
noncomputable section
namespace Pine71.Biv
private theorem rise14at28g0 : rapidRows 132102 28 14 180000000000000000 28 (132102*28) 3995473 [
  ⟨6319,2565,5711,48,503,3773388,78135326690403⟩,
  ⟨6276,2573,5699,48,499,3847416,78205063140199⟩,
  ⟨6234,2582,5688,48,501,3921445,78366799629147⟩,
  ⟨6193,2591,5678,48,503,3995473,78560886971188⟩] = true := by decide +kernel
private theorem rise14at28g1 : rapidRows 132102 28 14 180000000000000000 29 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,585,3847416,78796800239140⟩,
  ⟨6234,2582,5688,48,519,3921445,78365798320032⟩,
  ⟨6193,2591,5678,48,503,3995473,78562791000938⟩] = true := by decide +kernel
private theorem rise14at28g2 : rapidRows 132102 28 14 180000000000000000 30 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,667,3847416,78783415788930⟩,
  ⟨6234,2582,5688,48,462,3921445,78375493379956⟩,
  ⟨6193,2591,5678,48,569,3995473,78553733474909⟩] = true := by decide +kernel
private theorem rise14at28g3 : rapidRows 132102 28 14 180000000000000000 31 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,610,3847416,78797930742898⟩,
  ⟨6234,2582,5709,48,685,3995473,79053235667899⟩] = true := by decide +kernel
private theorem rise14at28g4 : rapidRows 132102 28 14 180000000000000000 32 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,693,3847416,78785936435779⟩,
  ⟨6234,2582,5709,48,767,3995473,79038434866545⟩] = true := by decide +kernel
private theorem rise14at28g5 : rapidRows 132102 28 14 180000000000000000 33 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,775,3847416,78773565156947⟩,
  ⟨6234,2582,5688,48,710,3921445,78343379772134⟩,
  ⟨6193,2591,5678,48,678,3995473,78543140314740⟩] = true := by decide +kernel
private theorem rise14at28g6 : rapidRows 132102 28 14 180000000000000000 34 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,857,3847416,78761030360235⟩,
  ⟨6234,2582,5688,48,793,3921445,78330899669284⟩,
  ⟨6193,2591,5678,48,761,3995473,78530760071102⟩] = true := by decide +kernel
private theorem rise14at28g7 : rapidRows 132102 28 14 180000000000000000 35 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,939,3847416,78748662367483⟩,
  ⟨6234,2582,5688,48,876,3921445,78318129795132⟩,
  ⟨6193,2591,5678,48,844,3995473,78518062604814⟩] = true := by decide +kernel
private theorem rise14at28g8 : rapidRows 132102 28 14 180000000000000000 36 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,1021,3847416,78736615545322⟩,
  ⟨6234,2582,5688,48,958,3921445,78305559139626⟩,
  ⟨6193,2591,5678,48,927,3995473,78505371240877⟩] = true := by decide +kernel
private theorem rise14at28g9 : rapidRows 132102 28 14 180000000000000000 37 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,1103,3847416,78725237187632⟩,
  ⟨6234,2582,5688,48,1041,3921445,78292853144956⟩,
  ⟨6193,2591,5678,48,1010,3995473,78492799894986⟩] = true := by decide +kernel
private theorem rise14at28g10 : rapidRows 132102 28 14 180000000000000000 38 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,1185,3847416,78714921069504⟩,
  ⟨6234,2582,5688,48,1123,3921445,78282212507731⟩,
  ⟨6193,2591,5678,48,1093,3995473,78480676403974⟩] = true := by decide +kernel
private theorem rise14at28g11 : rapidRows 132102 28 14 180000000000000000 39 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,1257,3847416,78709106904047⟩,
  ⟨6015,2492,5501,46,1164,3995473,68460174338331⟩] = true := by decide +kernel
private theorem rise14at28g12 : rapidRows 132102 28 14 180000000000000000 40 (132102*28) 3995473 [
  ⟨6319,2565,5731,48,1257,3847416,78724948578367⟩,
  ⟨6234,2582,5686,47,1265,3995473,78950948163376⟩] = true := by decide +kernel
private theorem rise14at28g13 : rapidRows 132102 28 14 180000000000000000 41 (132102*28) 3995473 [
  ⟨6319,2565,5749,47,1257,3995473,80090970957036⟩] = true := by decide +kernel
private theorem rise14at28g14 : rapidRows 132102 28 14 180000000000000000 42 (132102*28) 3995473 [
  ⟨6319,2565,5749,47,1257,3995473,80105327252767⟩] = true := by decide +kernel

theorem rise14at28 : Contact.RidgeGrid 132102 28 14 180000000000000000 := by
  refine split_ridge (l:=3995473) (by decide +kernel) ?_ (ts:=[
  ⟨5870,2465,5370,45,3999175,63853390810688⟩,
  ⟨5870,2465,5371,45,4002876,63882619056380⟩,
  ⟨5870,2465,5372,45,4006578,63911853895588⟩,
  ⟨5870,2465,5373,45,4010279,63941095327336⟩,
  ⟨5870,2465,5375,45,4017682,63999597964546⟩,
  ⟨6179,2595,5651,47,4025085,78671071100263⟩,
  ⟨6179,2595,5653,47,4032488,78739614623015⟩,
  ⟨6179,2595,5654,47,4039891,78773897316653⟩,
  ⟨6179,2595,5657,47,4054696,78876789113039⟩,
  ⟨6179,2595,5661,47,4069502,79014080136416⟩,
  ⟨6179,2595,5665,47,4084308,79151487621686⟩,
  ⟨6179,2595,5672,47,4113919,79392230741403⟩,
  ⟨5987,2634,5543,47,4173141,77254299779158⟩,
  ⟨5688,2503,5264,44,4232364,63333546813413⟩,
  ⟨6179,2595,5690,46,4291587,80835942690510⟩,
  ⟨5987,2634,5575,46,4410032,79186012637123⟩,
  ⟨5807,2671,5473,46,4528477,77773901602089⟩,
  ⟨5807,2671,5475,45,4646922,78736215782781⟩,
  ⟨5807,2671,5506,45,4765368,79837919895253⟩,
  ⟨5807,2671,5506,44,4883813,80795600943625⟩,
  ⟨5478,2739,5283,43,5120703,77667536254438⟩,
  ⟨5478,2739,5308,42,5357594,79647692871711⟩,
  ⟨5049,2827,4982,40,5594484,74533891798244⟩,
  ⟨5049,2827,5077,40,6068265,78073457502843⟩,
  ⟨4626,2914,4758,37,6542046,73803995801791⟩,
  ⟨4292,2983,4561,34,7489608,73094529021956⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise14at28g0 hj hj'
  · exact rapidRows_sound rise14at28g1 hj hj'
  · exact rapidRows_sound rise14at28g2 hj hj'
  · exact rapidRows_sound rise14at28g3 hj hj'
  · exact rapidRows_sound rise14at28g4 hj hj'
  · exact rapidRows_sound rise14at28g5 hj hj'
  · exact rapidRows_sound rise14at28g6 hj hj'
  · exact rapidRows_sound rise14at28g7 hj hj'
  · exact rapidRows_sound rise14at28g8 hj hj'
  · exact rapidRows_sound rise14at28g9 hj hj'
  · exact rapidRows_sound rise14at28g10 hj hj'
  · exact rapidRows_sound rise14at28g11 hj hj'
  · exact rapidRows_sound rise14at28g12 hj hj'
  · exact rapidRows_sound rise14at28g13 hj hj'
  · exact rapidRows_sound rise14at28g14 hj hj'
private theorem rise11at31g0 : rapidRows 132102 31 11 180000000000000000 31 (132102*31) 4254809 [
  ⟨7278,3632,7106,71,886,4254809,198968026969601⟩] = true := by decide +kernel
private theorem rise11at31g1 : rapidRows 132102 31 11 180000000000000000 32 (132102*31) 4254809 [
  ⟨7278,3632,7106,71,1002,4254809,198904407420030⟩] = true := by decide +kernel
private theorem rise11at31g2 : rapidRows 132102 31 11 180000000000000000 33 (132102*31) 4254809 [
  ⟨7278,3632,7106,71,1119,4254809,198840238350447⟩] = true := by decide +kernel
private theorem rise11at31g3 : rapidRows 132102 31 11 180000000000000000 34 (132102*31) 4254809 [
  ⟨7278,3632,7106,71,1039,4254809,198934450775581⟩] = true := by decide +kernel
private theorem rise11at31g4 : rapidRows 132102 31 11 180000000000000000 35 (132102*31) 4254809 [
  ⟨7278,3632,7106,71,1155,4254809,198888172248494⟩] = true := by decide +kernel
private theorem rise11at31g5 : rapidRows 132102 31 11 180000000000000000 36 (132102*31) 4254809 [
  ⟨7278,3632,7106,71,1271,4254809,198849747033454⟩] = true := by decide +kernel
private theorem rise11at31g6 : rapidRows 132102 31 11 180000000000000000 37 (132102*31) 4254809 [
  ⟨7278,3632,7106,71,1387,4254809,198823071047499⟩] = true := by decide +kernel
private theorem rise11at31g7 : rapidRows 132102 31 11 180000000000000000 38 (132102*31) 4254809 [
  ⟨7023,3504,6845,68,1451,4254809,172260410675937⟩] = true := by decide +kernel
private theorem rise11at31g8 : rapidRows 132102 31 11 180000000000000000 39 (132102*31) 4254809 [
  ⟨7312,3554,7107,70,1585,4254809,191657839397848⟩] = true := by decide +kernel
private theorem rise11at31g9 : rapidRows 132102 31 11 180000000000000000 40 (132102*31) 4254809 [
  ⟨7278,3632,7082,70,1736,4254809,198785387142058⟩] = true := by decide +kernel
private theorem rise11at31g10 : rapidRows 132102 31 11 180000000000000000 41 (132102*31) 4254809 [
  ⟨7278,3632,7082,70,1780,4254809,198858914779886⟩] = true := by decide +kernel
private theorem rise11at31g11 : rapidRows 132102 31 11 180000000000000000 42 (132102*31) 4254809 [
  ⟨7278,3632,7082,70,1780,4254809,198969020780561⟩] = true := by decide +kernel

theorem rise11at31 : Contact.RidgeGrid 132102 31 11 180000000000000000 := by
  refine split_ridge (l:=4254809) (by decide +kernel) ?_ (ts:=[
  ⟨6096,2926,5895,57,4281324,90356428337613⟩,
  ⟨6096,2926,5904,57,4307838,90697417599689⟩,
  ⟨6096,3048,5957,58,4413897,100001343781855⟩,
  ⟨6096,3048,5964,57,4519956,101338830337346⟩,
  ⟨6096,3048,5998,57,4626015,102771322779897⟩,
  ⟨5410,2921,5361,51,4732074,75887671395572⟩,
  ⟨5410,2921,5392,51,4838133,76984059303518⟩,
  ⟨6096,3536,6124,58,4944192,146569263563332⟩,
  ⟨6096,3536,6129,57,5050251,148541383916905⟩,
  ⟨6096,3536,6164,57,5156310,150648562213510⟩,
  ⟨2972,1724,2996,27,5262369,8551998177694⟩,
  ⟨4051,2552,4143,38,5368428,35831456505706⟩,
  ⟨3400,2142,3468,31,5474487,17974268260927⟩,
  ⟨3400,2142,3487,31,5580546,18218266629389⟩,
  ⟨4630,2917,4767,42,5686605,63673938731313⟩,
  ⟨4051,2552,4168,36,5792664,37727374592411⟩,
  ⟨3400,2142,3509,30,5898723,18921511494299⟩,
  ⟨5136,3236,5317,45,6004782,100198313080118⟩,
  ⟨4700,3290,4919,42,6110841,89207560611251⟩,
  ⟨4700,3290,4945,42,6216900,90352577315210⟩,
  ⟨4237,2966,4449,37,6322959,60316249907806⟩,
  ⟨4700,3290,4958,41,6429018,92513170195783⟩,
  ⟨3707,2595,3918,32,6535077,36150044556603⟩,
  ⟨5601,4761,5745,43,6641136,294213669996387⟩,
  ⟨5601,4761,5774,42,7065372,302534217734866⟩,
  ⟨5601,4761,5746,39,7489608,314159664288781⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise11at31g0 hj hj'
  · exact rapidRows_sound rise11at31g1 hj hj'
  · exact rapidRows_sound rise11at31g2 hj hj'
  · exact rapidRows_sound rise11at31g3 hj hj'
  · exact rapidRows_sound rise11at31g4 hj hj'
  · exact rapidRows_sound rise11at31g5 hj hj'
  · exact rapidRows_sound rise11at31g6 hj hj'
  · exact rapidRows_sound rise11at31g7 hj hj'
  · exact rapidRows_sound rise11at31g8 hj hj'
  · exact rapidRows_sound rise11at31g9 hj hj'
  · exact rapidRows_sound rise11at31g10 hj hj'
  · exact rapidRows_sound rise11at31g11 hj hj'
private theorem rise12at33g0 : rapidRows 132102 33 12 180000000000000000 33 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,759,4438692,149256334027735⟩] = true := by decide +kernel
private theorem rise12at33g1 : rapidRows 132102 33 12 180000000000000000 34 (132102*33) 4438692 [
  ⟨6440,3214,6231,58,662,4438692,129458953242724⟩] = true := by decide +kernel
private theorem rise12at33g2 : rapidRows 132102 33 12 180000000000000000 35 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,793,4438692,149262808476363⟩] = true := by decide +kernel
private theorem rise12at33g3 : rapidRows 132102 33 12 180000000000000000 36 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,899,4438692,149225243576480⟩] = true := by decide +kernel
private theorem rise12at33g4 : rapidRows 132102 33 12 180000000000000000 37 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,1006,4438692,149187533328050⟩] = true := by decide +kernel
private theorem rise12at33g5 : rapidRows 132102 33 12 180000000000000000 38 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,1112,4438692,149153212552320⟩] = true := by decide +kernel
private theorem rise12at33g6 : rapidRows 132102 33 12 180000000000000000 39 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,1219,4438692,149123536913044⟩] = true := by decide +kernel
private theorem rise12at33g7 : rapidRows 132102 33 12 180000000000000000 40 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,1325,4438692,149101916397874⟩] = true := by decide +kernel
private theorem rise12at33g8 : rapidRows 132102 33 12 180000000000000000 41 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,1432,4438692,149089069778790⟩] = true := by decide +kernel
private theorem rise12at33g9 : rapidRows 132102 33 12 180000000000000000 42 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,1538,4438692,149087440681850⟩] = true := by decide +kernel
private theorem rise12at33g10 : rapidRows 132102 33 12 180000000000000000 43 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,1632,4438692,149104707854782⟩] = true := by decide +kernel
private theorem rise12at33g11 : rapidRows 132102 33 12 180000000000000000 44 (132102*33) 4438692 [
  ⟨6674,3330,6455,60,1632,4438692,149182136807542⟩] = true := by decide +kernel
private theorem rise12at33g12 : rapidRows 132102 33 12 180000000000000000 45 (132102*33) 4438692 [
  ⟨6674,3330,6430,59,1632,4438692,149247499962710⟩] = true := by decide +kernel

theorem rise12at33 : Contact.RidgeGrid 132102 33 12 180000000000000000 := by
  refine split_ridge (l:=4438692) (by decide +kernel) ?_ (ts:=[
  ⟨5989,2875,5746,52,4445849,89311565893977⟩,
  ⟨5989,2875,5751,52,4474479,89504563995848⟩,
  ⟨5508,2644,5320,48,4588998,64784468684765⟩,
  ⟨5989,2875,5813,52,4703518,91913773666565⟩,
  ⟨6332,3166,6179,55,4818037,126772773708952⟩,
  ⟨6086,3408,6059,55,5047076,140818792850163⟩,
  ⟨6086,3408,6099,54,5276115,144781977721448⟩,
  ⟨6086,3408,6192,53,5734193,152100736738191⟩,
  ⟨5527,3482,5737,48,6192270,139710695878644⟩,
  ⟨5091,3538,5482,44,7108425,135937145402945⟩,
  ⟨5091,3538,5520,40,8024580,147858151277292⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise12at33g0 hj hj'
  · exact rapidRows_sound rise12at33g1 hj hj'
  · exact rapidRows_sound rise12at33g2 hj hj'
  · exact rapidRows_sound rise12at33g3 hj hj'
  · exact rapidRows_sound rise12at33g4 hj hj'
  · exact rapidRows_sound rise12at33g5 hj hj'
  · exact rapidRows_sound rise12at33g6 hj hj'
  · exact rapidRows_sound rise12at33g7 hj hj'
  · exact rapidRows_sound rise12at33g8 hj hj'
  · exact rapidRows_sound rise12at33g9 hj hj'
  · exact rapidRows_sound rise12at33g10 hj hj'
  · exact rapidRows_sound rise12at33g11 hj hj'
  · exact rapidRows_sound rise12at33g12 hj hj'
end Pine71.Biv
end
end UnitMapleRidge4
end

section
set_option autoImplicit false
set_option maxHeartbeats 44000000
set_option maxRecDepth 30000
noncomputable section
namespace Pine71.Biv
private theorem rise13at29g0 : rapidRows 132102 29 13 195000000000000000 29 (132102*29) 4231588 [
  ⟨6813,3000,6326,58,1110,3881493,120873798007983⟩,
  ⟨6780,3004,6296,57,1111,3931507,120793873747306⟩,
  ⟨6749,3010,6289,57,1114,3981521,120926979297252⟩,
  ⟨6718,3015,6282,57,1116,4031534,120978324792510⟩,
  ⟨6688,3021,6276,57,1118,4081548,121156640890912⟩,
  ⟨6658,3026,6247,56,1120,4131561,121250039602436⟩,
  ⟨6796,3054,6389,57,592,4181575,129767191513559⟩,
  ⟨6766,3059,6359,56,593,4231588,129858941023566⟩] = true := by decide +kernel
private theorem rise13at29g1 : rapidRows 132102 29 13 195000000000000000 30 (132102*29) 4231588 [
  ⟨6813,3000,6326,58,1110,3881493,120894393463908⟩,
  ⟨6780,3004,6296,57,1111,3931507,120813650790306⟩,
  ⟨6749,3010,6289,57,1114,3981521,120947744362596⟩,
  ⟨6718,3015,6282,57,1116,4031534,120999962864070⟩,
  ⟨6688,3021,6276,57,1118,4081548,121179217319416⟩,
  ⟨6658,3026,6247,56,1120,4131561,121271913479441⟩,
  ⟨6628,3031,6241,56,1121,4181575,121369591011457⟩,
  ⟨6766,3059,6359,56,593,4231588,129863104934806⟩] = true := by decide +kernel
private theorem rise13at29g2 : rapidRows 132102 29 13 195000000000000000 31 (132102*29) 4231588 [
  ⟨6813,3000,6326,58,1110,3881493,120915003439833⟩,
  ⟨6780,3004,6296,57,1111,3931507,120833495716506⟩,
  ⟨6749,3010,6289,57,1114,3981521,120968523749028⟩,
  ⟨6718,3015,6282,57,1116,4031534,121021673819924⟩,
  ⟨6858,3042,6402,57,729,4081548,129373961319502⟩,
  ⟨6828,3049,6396,57,703,4131561,129675072817304⟩,
  ⟨6796,3054,6389,57,676,4181575,129751645278516⟩,
  ⟨6766,3059,6359,56,650,4231588,129851643997892⟩] = true := by decide +kernel
private theorem rise13at29g3 : rapidRows 132102 29 13 195000000000000000 32 (132102*29) 4231588 [
  ⟨6987,3020,6455,58,930,3881493,128975305184747⟩,
  ⟨6955,3026,6448,58,905,3931507,129143911158853⟩,
  ⟨6922,3032,6440,58,879,3981521,129261756250814⟩,
  ⟨6891,3038,6411,57,853,4031534,129452662923749⟩,
  ⟨6858,3042,6402,57,826,4081548,129346907252777⟩,
  ⟨6828,3049,6396,57,801,4131561,129648017874423⟩,
  ⟨6796,3054,6389,57,774,4181575,129725154328309⟩,
  ⟨6766,3059,6359,56,582,4231588,129874015953031⟩] = true := by decide +kernel
private theorem rise13at29g4 : rapidRows 132102 29 13 195000000000000000 33 (132102*29) 4231588 [
  ⟨6829,3048,6354,58,1036,3931507,126284618722150⟩,
  ⟨6922,3032,6440,58,976,3981521,129232978359774⟩,
  ⟨6891,3038,6411,57,950,4031534,129424174868036⟩,
  ⟨6858,3042,6419,57,924,4131561,130165143558668⟩,
  ⟨6796,3054,6405,57,872,4231588,130497831091123⟩] = true := by decide +kernel
private theorem rise13at29g5 : rapidRows 132102 29 13 195000000000000000 34 (132102*29) 4231588 [
  ⟨6829,3048,6338,58,1134,3881493,125471490611800⟩,
  ⟨6955,3026,6448,58,1098,3931507,129088097875682⟩,
  ⟨6922,3032,6440,58,1073,3981521,129204917050542⟩,
  ⟨6891,3038,6411,57,1047,4031534,129395617182276⟩,
  ⟨6707,3069,6307,57,1030,4131561,126785449113930⟩,
  ⟨6796,3054,6405,57,970,4231588,130468503191202⟩] = true := by decide +kernel
private theorem rise13at29g6 : rapidRows 132102 29 13 195000000000000000 35 (132102*29) 4231588 [
  ⟨6854,3042,6344,58,1163,3843983,125286028048514⟩,
  ⟨5814,2553,5381,49,931,3856486,63556062807623⟩,
  ⟨6797,3002,6292,57,1111,3881493,120569970043931⟩,
  ⟨6780,3004,6296,57,1111,3931507,120913220887446⟩,
  ⟨6749,3010,6289,57,1114,3981521,121052122331253⟩,
  ⟨6891,3038,6411,57,1145,4031534,129367338863051⟩,
  ⟨6858,3042,6402,57,954,4081548,129333246011530⟩,
  ⟨6828,3049,6396,57,929,4131561,129633844253945⟩,
  ⟨6796,3054,6389,57,902,4181575,129710508903973⟩,
  ⟨6766,3059,6359,56,876,4231588,129810644428553⟩] = true := by decide +kernel
private theorem rise13at29g7 : rapidRows 132102 29 13 195000000000000000 36 (132102*29) 4231588 [
  ⟨6939,3017,6405,58,1242,3837731,126188706690424⟩,
  ⟨6500,2871,6016,55,1124,3843983,100329278329124⟩,
  ⟨6878,3025,6363,58,1124,3847109,124846177235036⟩,
  ⟨6291,2760,5820,53,1120,3850235,86912057019925⟩,
  ⟨6879,3034,6365,58,1207,3851798,125656951912119⟩,
  ⟨6673,2907,6169,56,1147,3853361,108543196986595⟩,
  ⟨6920,3025,6397,58,1211,3856486,126478364929404⟩,
  ⟨6643,2921,6149,56,1139,3859612,108714675559490⟩,
  ⟨6554,2877,6062,55,1162,3861175,102668623222971⟩,
  ⟨6873,3040,6364,58,1225,3862738,126097621039474⟩,
  ⟨6602,2923,6121,56,1225,3865864,107592529435390⟩,
  ⟨6560,2857,6069,55,1115,3868990,101545689827294⟩,
  ⟨6747,2975,6255,57,1123,3881493,116681333991350⟩,
  ⟨6786,3036,6288,57,1215,3893997,123110750821062⟩,
  ⟨6773,3006,6282,57,1112,3906500,120429838683056⟩,
  ⟨6764,3007,6284,57,1113,3931507,120600808509317⟩,
  ⟨6749,3010,6281,57,1114,3956514,120694207300747⟩,
  ⟨6906,3034,6405,57,1090,3981521,128776285493233⟩,
  ⟨6737,3064,6296,57,1087,4031534,125851044959103⟩,
  ⟨6858,3042,6402,57,1051,4081548,129311071713206⟩,
  ⟨6828,3049,6396,57,1026,4131561,129611769014040⟩,
  ⟨6796,3054,6389,57,1000,4181575,129688243174211⟩,
  ⟨6766,3059,6359,56,974,4231588,129788023827091⟩] = true := by decide +kernel
private theorem rise13at29g8 : rapidRows 132102 29 13 195000000000000000 37 (132102*29) 4231588 [
  ⟨6894,3026,6374,58,1354,3843983,125389990111319⟩,
  ⟨6931,3018,6405,58,1242,3856486,126292688228730⟩,
  ⟨6932,3019,6410,58,1198,3868990,126638965869189⟩,
  ⟨6809,2999,6301,57,1231,3881493,120747959306251⟩,
  ⟨6813,3027,6306,57,1278,3887745,123249371682651⟩,
  ⟨6861,3016,6343,57,1257,3890871,124154160937347⟩,
  ⟨6780,2967,6262,56,1272,3893997,117354782621184⟩,
  ⟨6852,3004,6341,57,1265,3906500,123058820142116⟩,
  ⟨5833,2543,5390,48,1045,3919004,63953001593742⟩,
  ⟨6452,2858,5984,54,1179,3925256,98989158953018⟩,
  ⟨6772,3058,6290,57,1214,3931507,125037903642158⟩,
  ⟨6767,3058,6290,57,1210,3944011,125037374113796⟩,
  ⟨6915,3033,6404,57,1194,3956514,128620722773454⟩,
  ⟨6906,3034,6405,57,1187,3981521,128755299296427⟩,
  ⟨6891,3038,6402,57,1175,4006528,128949258702137⟩,
  ⟨6875,3040,6399,57,1162,4031534,128970843061332⟩,
  ⟨6858,3042,6402,57,1149,4081548,129289917631780⟩,
  ⟨6828,3049,6396,57,1124,4131561,129590813430625⟩,
  ⟨6796,3054,6365,56,1098,4181575,129638316067153⟩,
  ⟨6766,3059,6359,56,1072,4231588,129766078368592⟩] = true := by decide +kernel
private theorem rise13at29g9 : rapidRows 132102 29 13 195000000000000000 38 (132102*29) 4231588 [
  ⟨6987,3020,6455,58,1347,3881493,128910852917872⟩,
  ⟨6780,3004,6296,57,1352,3931507,120876667692930⟩,
  ⟨6767,3058,6294,57,1308,3956514,125212967219148⟩,
  ⟨6906,3034,6405,57,1284,3981521,128735796304410⟩,
  ⟨6737,3064,6296,57,1283,4031534,125808102420026⟩,
  ⟨6858,3042,6402,57,1246,4081548,129270975866871⟩,
  ⟨6828,3049,6396,57,1221,4131561,129572330967702⟩,
  ⟨6796,3054,6365,56,1196,4181575,129616976310255⟩,
  ⟨6766,3059,6359,56,1170,4231588,129745405387337⟩] = true := by decide +kernel
private theorem rise13at29g10 : rapidRows 132102 29 13 195000000000000000 39 (132102*29) 4231588 [
  ⟨6829,3048,6332,57,1457,3931507,126233163956107⟩,
  ⟨6767,3058,6319,57,1406,4031534,126426289891541⟩,
  ⟨6858,3042,6402,57,1344,4081548,129253748900306⟩,
  ⟨6828,3049,6396,57,1319,4131561,129555554652468⟩,
  ⟨6796,3054,6365,56,1293,4181575,129597156613713⟩,
  ⟨6766,3059,6359,56,1268,4231588,129726121325246⟩] = true := by decide +kernel
private theorem rise13at29g11 : rapidRows 132102 29 13 195000000000000000 40 (132102*29) 4231588 [
  ⟨6742,2914,6254,55,1428,4031534,113809131117330⟩,
  ⟨6707,3069,6307,57,1454,4131561,126736063689717⟩,
  ⟨6796,3054,6365,56,1391,4181575,129579458369848⟩,
  ⟨6766,3059,6359,56,1366,4231588,129708582419022⟩] = true := by decide +kernel
private theorem rise13at29g12 : rapidRows 132102 29 13 195000000000000000 41 (132102*29) 4231588 [
  ⟨6987,3020,6482,57,1480,4031534,131380816141862⟩,
  ⟨6858,3042,6419,57,1491,4131561,130101878486574⟩,
  ⟨6796,3054,6381,56,1489,4231588,130369975559271⟩] = true := by decide +kernel
private theorem rise13at29g13 : rapidRows 132102 29 13 195000000000000000 42 (132102*29) 4231588 [
  ⟨6987,3020,6482,57,1480,4031534,131414451395767⟩,
  ⟨6858,3042,6427,56,1491,4231588,131701218677616⟩] = true := by decide +kernel

theorem rise13at29 : Contact.RidgeGrid 132102 29 13 195000000000000000 := by
  refine split_ridge (l:=4231588) (by decide +kernel) ?_ (ts:=[
  ⟨6349,2921,5977,53,4238733,104306012218619⟩,
  ⟨6349,2921,5979,53,4245878,104392183053061⟩,
  ⟨5815,2675,5465,48,4260167,73461889049332⟩,
  ⟨5815,2675,5471,48,4288746,73661570564810⟩,
  ⟨5815,2675,5484,48,4345905,74095080072706⟩,
  ⟨5815,2675,5500,48,4403063,74630254008932⟩,
  ⟨6349,2921,6023,52,4517379,107376008607562⟩,
  ⟨6287,3144,6063,54,4631696,124342575945179⟩,
  ⟨6287,3144,6069,53,4746012,125967391863825⟩,
  ⟨6287,3144,6130,53,4974645,129116534275970⟩,
  ⟨5774,3233,5727,50,5203278,119194067966108⟩,
  ⟨5774,3233,5810,49,5660544,125031010014502⟩,
  ⟨5272,3321,5424,45,6117810,116890872442038⟩,
  ⟨5272,3321,5463,43,6575076,122589087407958⟩,
  ⟨4877,3390,5200,39,7489608,119979183593071⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise13at29g0 hj hj'
  · exact rapidRows_sound rise13at29g1 hj hj'
  · exact rapidRows_sound rise13at29g2 hj hj'
  · exact rapidRows_sound rise13at29g3 hj hj'
  · exact rapidRows_sound rise13at29g4 hj hj'
  · exact rapidRows_sound rise13at29g5 hj hj'
  · exact rapidRows_sound rise13at29g6 hj hj'
  · exact rapidRows_sound rise13at29g7 hj hj'
  · exact rapidRows_sound rise13at29g8 hj hj'
  · exact rapidRows_sound rise13at29g9 hj hj'
  · exact rapidRows_sound rise13at29g10 hj hj'
  · exact rapidRows_sound rise13at29g11 hj hj'
  · exact rapidRows_sound rise13at29g12 hj hj'
  · exact rapidRows_sound rise13at29g13 hj hj'
private theorem rise12at31g0 : rapidRows 132102 31 12 180000000000000000 31 (132102*31) 4322472 [
  ⟨7125,3489,6823,66,1291,4124064,178471178936894⟩,
  ⟨7107,3492,6797,65,1292,4152408,178593449516576⟩,
  ⟨7374,3480,7039,66,758,4209096,192376315939825⟩,
  ⟨7351,3493,7065,66,724,4322472,195647267324040⟩] = true := by decide +kernel
private theorem rise12at31g1 : rapidRows 132102 31 12 180000000000000000 32 (132102*31) 4322472 [
  ⟨7369,3454,7036,66,898,4209096,189154930038798⟩,
  ⟨7232,3530,6977,66,845,4322472,193727277305338⟩] = true := by decide +kernel
private theorem rise12at31g2 : rapidRows 132102 31 12 180000000000000000 33 (132102*31) 4322472 [
  ⟨7340,3440,7057,66,1004,4322472,188900123911704⟩] = true := by decide +kernel
private theorem rise12at31g3 : rapidRows 132102 31 12 180000000000000000 34 (132102*31) 4322472 [
  ⟨7340,3440,7057,66,1115,4322472,188847434773197⟩] = true := by decide +kernel
private theorem rise12at31g4 : rapidRows 132102 31 12 180000000000000000 35 (132102*31) 4322472 [
  ⟨7306,3519,7013,67,1253,4209096,193179347691824⟩,
  ⟨7232,3530,6977,66,993,4322472,193694742837922⟩] = true := by decide +kernel
private theorem rise12at31g5 : rapidRows 132102 31 12 180000000000000000 36 (132102*31) 4322472 [
  ⟨7306,3519,7013,67,1365,4209096,193133136245228⟩,
  ⟨7232,3530,6977,66,1106,4322472,193651256719423⟩] = true := by decide +kernel
private theorem rise12at31g6 : rapidRows 132102 31 12 180000000000000000 37 (132102*31) 4322472 [
  ⟨7369,3454,7036,66,1264,4209096,189060070144510⟩,
  ⟨7232,3530,6977,66,1219,4322472,193612037863676⟩] = true := by decide +kernel
private theorem rise12at31g7 : rapidRows 132102 31 12 180000000000000000 38 (132102*31) 4322472 [
  ⟨7369,3454,7036,66,1375,4209096,189035628839846⟩,
  ⟨7232,3530,6977,66,1332,4322472,193579790616920⟩] = true := by decide +kernel
private theorem rise12at31g8 : rapidRows 132102 31 12 180000000000000000 39 (132102*31) 4322472 [
  ⟨7369,3454,7036,66,1485,4209096,189021581185064⟩,
  ⟨7232,3530,6977,66,1445,4322472,193556664487604⟩] = true := by decide +kernel
private theorem rise12at31g9 : rapidRows 132102 31 12 180000000000000000 40 (132102*31) 4322472 [
  ⟨7306,3519,6989,66,1626,4209096,193127778239817⟩,
  ⟨7351,3493,7065,66,1542,4322472,195429255967042⟩] = true := by decide +kernel
private theorem rise12at31g10 : rapidRows 132102 31 12 180000000000000000 41 (132102*31) 4322472 [
  ⟨7305,3519,7031,66,1724,4322472,196018832973860⟩] = true := by decide +kernel
private theorem rise12at31g11 : rapidRows 132102 31 12 180000000000000000 42 (132102*31) 4322472 [
  ⟨7305,3519,7031,66,1724,4322472,196111172537828⟩] = true := by decide +kernel
private theorem rise12at31g12 : rapidRows 132102 31 12 180000000000000000 43 (132102*31) 4322472 [
  ⟨7305,3519,7006,65,1724,4322472,196118292535436⟩] = true := by decide +kernel

theorem rise12at31 : Contact.RidgeGrid 132102 31 12 180000000000000000 := by
  refine split_ridge (l:=4322472) (by decide +kernel) ?_ (ts:=[
  ⟨5863,2814,5619,52,4325960,80760272702518⟩,
  ⟨5863,2814,5620,52,4332937,80795741930774⟩,
  ⟨5863,2814,5623,52,4346891,80902193754976⟩,
  ⟨5863,2814,5629,52,4374799,81116144874575⟩,
  ⟨5863,2814,5643,52,4430615,81617019169841⟩,
  ⟨6376,3060,6154,56,4542246,115630060725030⟩,
  ⟨6177,3088,6014,55,4653878,112402730472601⟩,
  ⟨6177,3088,6020,54,4765510,113897598637233⟩,
  ⟨5680,2840,5548,49,4877142,82512617575123⟩,
  ⟨4277,2310,4231,38,4988773,31552452181201⟩,
  ⟨5903,3719,5971,55,5212037,162739505211309⟩,
  ⟨5903,3719,6009,54,5435300,167272338088145⟩,
  ⟨5903,3719,6061,52,5881826,175163657187516⟩,
  ⟨5445,3784,5811,48,6774879,171420797094214⟩,
  ⟨5445,3784,5872,44,7667932,186905748246403⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise12at31g0 hj hj'
  · exact rapidRows_sound rise12at31g1 hj hj'
  · exact rapidRows_sound rise12at31g2 hj hj'
  · exact rapidRows_sound rise12at31g3 hj hj'
  · exact rapidRows_sound rise12at31g4 hj hj'
  · exact rapidRows_sound rise12at31g5 hj hj'
  · exact rapidRows_sound rise12at31g6 hj hj'
  · exact rapidRows_sound rise12at31g7 hj hj'
  · exact rapidRows_sound rise12at31g8 hj hj'
  · exact rapidRows_sound rise12at31g9 hj hj'
  · exact rapidRows_sound rise12at31g10 hj hj'
  · exact rapidRows_sound rise12at31g11 hj hj'
  · exact rapidRows_sound rise12at31g12 hj hj'
private theorem rise13at33g0 : rapidRows 132102 33 13 195000000000000000 33 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,576,4461288,77405217413884⟩] = true := by decide +kernel
private theorem rise13at33g1 : rapidRows 132102 33 13 195000000000000000 34 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,516,4461288,77421219380187⟩] = true := by decide +kernel
private theorem rise13at33g2 : rapidRows 132102 33 13 195000000000000000 35 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,603,4461288,77406433413526⟩] = true := by decide +kernel
private theorem rise13at33g3 : rapidRows 132102 33 13 195000000000000000 36 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,690,4461288,77390094479389⟩] = true := by decide +kernel
private theorem rise13at33g4 : rapidRows 132102 33 13 195000000000000000 37 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,777,4461288,77373043108521⟩] = true := by decide +kernel
private theorem rise13at33g5 : rapidRows 132102 33 13 195000000000000000 38 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,864,4461288,77356209582627⟩] = true := by decide +kernel
private theorem rise13at33g6 : rapidRows 132102 33 13 195000000000000000 39 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,951,4461288,77340470969044⟩] = true := by decide +kernel
private theorem rise13at33g7 : rapidRows 132102 33 13 195000000000000000 40 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,1038,4461288,77326674435389⟩] = true := by decide +kernel
private theorem rise13at33g8 : rapidRows 132102 33 13 195000000000000000 41 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,1124,4461288,77315771033372⟩] = true := by decide +kernel
private theorem rise13at33g9 : rapidRows 132102 33 13 195000000000000000 42 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,1211,4461288,77307529849643⟩] = true := by decide +kernel
private theorem rise13at33g10 : rapidRows 132102 33 13 195000000000000000 43 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,1298,4461288,77302685682061⟩] = true := by decide +kernel
private theorem rise13at33g11 : rapidRows 132102 33 13 195000000000000000 44 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,1331,4461288,77319129708269⟩] = true := by decide +kernel
private theorem rise13at33g12 : rapidRows 132102 33 13 195000000000000000 45 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,1331,4461288,77346960799469⟩] = true := by decide +kernel
private theorem rise13at33g13 : rapidRows 132102 33 13 195000000000000000 46 (132102*33) 4461288 [
  ⟨5801,2716,5512,48,1331,4461288,77375129806491⟩] = true := by decide +kernel

theorem rise13at33 : Contact.RidgeGrid 132102 33 13 195000000000000000 := by
  refine split_ridge (l:=4461288) (by decide +kernel) ?_ (ts:=[
  ⟨5883,2706,5577,48,4465041,79144428306434⟩,
  ⟨5883,2706,5577,48,4480052,79144428306434⟩,
  ⟨5883,2706,5603,48,4600144,80057497967592⟩,
  ⟨5883,2706,5605,47,4720236,81046897712810⟩,
  ⟨5883,2706,5637,47,4840328,82194302181270⟩,
  ⟨5518,2759,5396,46,5080512,77647719550740⟩,
  ⟨5518,2759,5425,45,5320696,79681375882251⟩,
  ⟨5050,2828,5088,42,5801064,74381391133720⟩,
  ⟨4596,2895,4719,38,6281432,68699195898601⟩,
  ⟨4596,2895,4820,36,7242168,75018047738460⟩,
  ⟨4241,2947,4567,32,8202904,73315008197237⟩]) (by decide +kernel)
  intro r j hr hr' hj hj'
  interval_cases r
  · exact rapidRows_sound rise13at33g0 hj hj'
  · exact rapidRows_sound rise13at33g1 hj hj'
  · exact rapidRows_sound rise13at33g2 hj hj'
  · exact rapidRows_sound rise13at33g3 hj hj'
  · exact rapidRows_sound rise13at33g4 hj hj'
  · exact rapidRows_sound rise13at33g5 hj hj'
  · exact rapidRows_sound rise13at33g6 hj hj'
  · exact rapidRows_sound rise13at33g7 hj hj'
  · exact rapidRows_sound rise13at33g8 hj hj'
  · exact rapidRows_sound rise13at33g9 hj hj'
  · exact rapidRows_sound rise13at33g10 hj hj'
  · exact rapidRows_sound rise13at33g11 hj hj'
  · exact rapidRows_sound rise13at33g12 hj hj'
  · exact rapidRows_sound rise13at33g13 hj hj'
end Pine71.Biv
end
end
end
