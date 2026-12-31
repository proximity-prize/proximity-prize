import ProximityPrize.SubmissionLower.BevelTangent
import ProximityPrize.SubmissionLower.BevelPoint
import ProximityPrize.SubmissionLower.QuinticRelation
import ProximityPrize.SubmissionLower.TaxRank
import ProximityPrize.SubmissionLower.EarlyStep9
import ProximityPrize.SubmissionLower.Slateord9_5

set_option linter.all false
set_option Elab.async false

section UnitShoreGrid
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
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


end Aster71.Biv
end
end UnitShoreGrid

section UnitUpland
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

open Aster71.Bevel Aster71.Bevel.Flat

theorem ridge_cost (h : Rich fam jets R H n) (g : Source ρ fam R E)
    (hd : Fits fam d) (hm : meter H.totalDegree (Raw.index H) a w j (topSlope H) m e δ=true)
    (hg : advantage H.totalDegree (Raw.index H) a w j (topSlope H) d
       (limitAt d (altitude d H) m e) (altitude d H) δ)
    (ht₀ : Tight d H.totalDegree (Raw.index H) n a w t)
    (hL : limitAt d (altitude d H) m e ≤ t*178315) : False := by
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  have ha := h.toAtom
  have ht : ∀ i,Aster71.Contact.Precision (grid ρ i) (word ρ fam i) H (μ i) :=
    fun i => ⟨(hμ i).divides,(hμ i).next⟩
  obtain ⟨F,hF,hn,he⟩ := Aster71.Bevel.Flat.separate ha ht IRSProfile.card_index hm hg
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
    (hd : d ≤ 132104) (hf : Fits fam d) : False := by
  by_cases he : (H.totalDegree+Raw.index H)*178315 ≤ altitude d H
  · exact hh.tall.sound.not_ge (tall_cost h g he hd hf).le
  have hs := Aster71.Bevel.slope_range H
  rcases hh.supply (altitude d H) (altitude_degree d h.prime.ne_zero) (le_of_not_ge he)
    (Aster71.Bevel.topSlope H) hs.1 hs.2 with ⟨a,w,y,m,e,δ,t,hm,hg,ht,hl⟩ | ⟨a,w,m,e,δ,hm,hg,hc⟩
  · exact ridge_cost h g hf hm hg ht hl
  exact tight_cost h g.seed g.table hf hm hg hc

end Aster71.Contact
end

section
noncomputable section
namespace Aster71.Biv
open Aster71.Bevel Aster71.Bevel.Flat Finset
open scoped Classical
variable {a b d e i j l m n p q u w y L δ r x : ℕ}

def ridgeInterval (b u d r n i l a w y m e δ : ℕ) :=
  decide ((d≤178315 ∧ e*(l+178315-d)+l≤m*178315) ∧ d*a≤Contact.limitAt d l m e ∧ (let t := (Contact.limitAt d i m e + 178314)/178315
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

end Aster71.Biv
end
end
end UnitUpland

section UnitUplandStep
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

theorem Rise.sound (src : Source ρ fam R E) (fit : Fits fam 132104)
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
  ∃ n, Rise b u n ∧ (GridCertificate 132104 b u n ∨ RidgeGrid 132104 b u n)

theorem RidgeCase.reject (src : Source ρ fam R E) (fit : Fits fam 132104)
    (h : Rich fam jets R H (openingPrice H.totalDegree (Raw.index H)))
    (d : RidgeCase H.totalDegree (Raw.index H)) : False := by
  obtain ⟨_,r,hg⟩ := d
  rcases hg with hm|hm
  · exact grid_reject src (r.sound src fit h) hm le_rfl fit
  exact ridge_reject src (r.sound src fit h) hm le_rfl fit

end Aster71.Contact
end
end UnitUplandStep

section UnitGrid00
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box7_26 : Contact.GridCertificate 132104 26 7 65000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨4270,2562,4419,60,3741316,27290038496168⟩,
    ⟨4270,2562,4448,57,4047513,28717682113793⟩,
    ⟨2974,1784,3119,38,4353710,7065564433574⟩,
    ⟨2974,1784,3129,36,4659906,7400040471162⟩,
    ⟨2974,2201,3221,37,4966103,12347668172424⟩,
    ⟨2974,2201,3223,35,5272299,12887446759543⟩,
    ⟨2974,2201,3252,34,5578496,13460791186016⟩,
    ⟨2974,2201,3277,33,5884692,14026904614973⟩]) (by decide +kernel)
theorem box3_16 : Contact.GridCertificate 132104 16 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,7645,12083,286,2432479,994347963174941⟩,
    ⟨11000,7645,12205,262,2751038,1089381811227045⟩,
    ⟨11000,8250,12881,250,3388156,1530295744352033⟩]) (by decide +kernel)
theorem box6_27 : Contact.GridCertificate 132104 27 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2736,1724,2946,40,4146603,5268996653570⟩,
    ⟨2500,1737,2735,34,4725966,4991085748860⟩,
    ⟨2329,1747,2646,29,5884692,5215317906516⟩]) (by decide +kernel)
theorem box4_22 : Contact.GridCertificate 132104 22 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨4347,3021,4788,84,3339086,32779392030353⟩,
    ⟨4347,3021,4810,76,3771532,35743795575617⟩,
    ⟨4041,3031,4699,67,4636424,37307193637440⟩]) (by decide +kernel)
theorem box5_23 : Contact.GridCertificate 132104 23 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2599,1637,2808,45,3527338,3645769357416⟩,
    ⟨2371,1648,2597,38,4015916,3434011643927⟩,
    ⟨2208,1656,2530,33,4993072,3596132334093⟩]) (by decide +kernel)
theorem box3_22 : Contact.GridCertificate 132104 22 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12967,233,3682370,1686589944848732⟩,
    ⟨11000,8800,13090,199,4458100,2261628838040032⟩]) (by decide +kernel)
theorem box3_30 : Contact.GridCertificate 132104 30 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨9575,7181,11232,151,4924146,1237339202179380⟩,
    ⟨8983,7186,10727,125,5884692,1289024092172549⟩]) (by decide +kernel)
theorem box6_33 : Contact.GridCertificate 132104 33 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2025,1407,2307,26,5657298,2502846936975⟩,
    ⟨1884,1413,2141,20,6954636,2547241625676⟩]) (by decide +kernel)
theorem box4_30 : Contact.GridCertificate 132104 30 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3143,2184,3623,47,5013308,12412201385053⟩,
    ⟨2919,2189,3417,38,6063016,12738172162037⟩]) (by decide +kernel)
theorem box4_23 : Contact.GridCertificate 132104 23 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨4148,2883,4800,79,3926754,31171383617977⟩,
    ⟨3856,2892,4465,61,4814748,31840826912267⟩]) (by decide +kernel)
theorem box5_28 : Contact.GridCertificate 132104 28 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1927,1339,2189,29,4792026,1733913633802⟩,
    ⟨1793,1345,2058,23,5884692,1783408079910⟩]) (by decide +kernel)
theorem box4_33 : Contact.GridCertificate 132104 33 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2643,1982,3073,37,5478974,8016680268269⟩,
    ⟨2643,1982,3065,31,6597988,9153357368013⟩]) (by decide +kernel)
theorem box5_39 : Contact.GridCertificate 132104 39 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1364,948,1533,15,6499468,545606261588⟩,
    ⟨1267,950,1439,12,7846256,557131431077⟩]) (by decide +kernel)
theorem box3_43 : Contact.GridCertificate 132104 43 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6196,4957,7744,70,8202904,401561133811934⟩]) (by decide +kernel)
theorem box3_33 : Contact.GridCertificate 132104 33 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨3254,2538,4065,47,6419664,22851553108936⟩]) (by decide +kernel)
end Aster71.Biv
end
end UnitGrid00

section UnitGrid01
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box6_23 : Contact.GridCertificate 132104 23 6 65000000000000000 :=
  grid_sound (xs:=[
    ⟨9775,5621,9949,154,3105404,579444893489202⟩,
    ⟨10425,5838,10669,164,3172049,718378650507188⟩,
    ⟨9381,5910,9688,147,3305339,623913884393804⟩,
    ⟨9381,5910,9919,148,3571919,658613490884567⟩,
    ⟨8582,5964,9378,132,4105078,631097169456313⟩,
    ⟨8582,5964,9500,122,4638237,689764185130602⟩,
    ⟨8006,6004,9027,108,5171396,671616601449210⟩]) (by decide +kernel)
theorem box3_17 : Contact.GridCertificate 132104 17 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,7645,12306,285,2576150,1047700633014079⟩,
    ⟨11000,7645,12421,261,2906260,1145016388535760⟩,
    ⟨11000,8250,12886,238,3566480,1598354386340416⟩]) (by decide +kernel)
theorem box6_28 : Contact.GridCertificate 132104 28 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2634,1659,2828,37,4290274,4622480267458⟩,
    ⟨2406,1672,2640,32,4881188,4392506107969⟩,
    ⟨2241,1681,2542,27,6063016,4574234734453⟩]) (by decide +kernel)
theorem box7_33 : Contact.GridCertificate 132104 33 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1686,1062,1802,20,5053210,898379123852⟩,
    ⟨1540,1070,1671,17,5746460,848839445308⟩,
    ⟨1436,1077,1638,15,7132960,894337487965⟩]) (by decide +kernel)
theorem box5_24 : Contact.GridCertificate 132104 24 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2484,1565,2673,41,3671009,3121884416859⟩,
    ⟨2266,1575,2481,35,4171138,2946612673448⟩,
    ⟨2111,1583,2402,30,5171396,3075032582193⟩]) (by decide +kernel)
theorem box3_23 : Contact.GridCertificate 132104 23 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12925,222,3837592,1742644593540515⟩,
    ⟨11000,8800,13077,191,4636424,2340550043074314⟩]) (by decide +kernel)
theorem box3_31 : Contact.GridCertificate 132104 31 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨9255,6941,10961,145,5079368,1115608430088428⟩,
    ⟨8681,6945,10354,117,6063016,1154279917676227⟩]) (by decide +kernel)
theorem box6_34 : Contact.GridCertificate 132104 34 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1961,1363,2212,24,5812520,2227936159629⟩,
    ⟨1825,1369,2078,19,7132960,2291529259811⟩]) (by decide +kernel)
theorem box7_36 : Contact.GridCertificate 132104 36 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1406,977,1583,16,6212126,635014704293⟩,
    ⟨1310,982,1456,12,7667932,643031383058⟩]) (by decide +kernel)
theorem box4_24 : Contact.GridCertificate 132104 24 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3967,2757,4569,72,4081976,26771069407400⟩,
    ⟨3687,2765,4290,57,4993072,27488562069785⟩]) (by decide +kernel)
theorem box5_29 : Contact.GridCertificate 132104 29 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1858,1291,2106,27,4947248,1531803103556⟩,
    ⟨1728,1296,1963,21,6063016,1566633788593⟩]) (by decide +kernel)
theorem box4_34 : Contact.GridCertificate 132104 34 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2563,1922,2983,35,5634196,7262269143136⟩,
    ⟨2563,1922,3001,30,6776312,8316744043903⟩]) (by decide +kernel)
theorem box5_40 : Contact.GridCertificate 132104 40 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1328,923,1526,15,6654690,508717431610⟩,
    ⟨1235,926,1380,11,8024580,507958311210⟩]) (by decide +kernel)
theorem box3_34 : Contact.GridCertificate 132104 34 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7891,6313,9896,111,6597988,870572606357581⟩]) (by decide +kernel)
theorem box3_37 : Contact.GridCertificate 132104 37 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7231,5785,9101,95,7132960,660387731961532⟩]) (by decide +kernel)
end Aster71.Biv
end
end UnitGrid01

section UnitGrid02
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box8_28 : Contact.GridCertificate 132104 28 8 65000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨5785,3124,5829,71,3869379,78363430082635⟩,
    ⟨5914,3430,6011,72,4039398,102537322510058⟩,
    ⟨3541,2231,3667,43,4379436,16490374433043⟩,
    ⟨5797,4029,6075,68,4719474,155176764823686⟩,
    ⟨5797,4029,6085,64,5059512,162807150396355⟩,
    ⟨5417,4063,5939,61,5739588,160680431385990⟩,
    ⟨5417,4063,6023,57,6419664,174793663299852⟩]) (by decide +kernel)
theorem box3_18 : Contact.GridCertificate 132104 18 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,7645,12283,269,2719821,1092298202728619⟩,
    ⟨11000,7645,12419,248,3061482,1194151797361421⟩,
    ⟨11000,8250,12888,227,3744804,1666221700035403⟩]) (by decide +kernel)
theorem box6_29 : Contact.GridCertificate 132104 29 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2538,1599,2737,35,4433945,4089639756001⟩,
    ⟨2318,1611,2546,30,5036410,3877126909576⟩,
    ⟨2159,1619,2476,26,6241340,4052295201722⟩]) (by decide +kernel)
theorem box4_20 : Contact.GridCertificate 132104 20 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨5278,3325,5738,107,3051744,53180110333504⟩,
    ⟨4807,3341,5335,92,3461088,50048254468886⟩,
    ⟨4471,3353,5198,80,4279776,52349432083479⟩]) (by decide +kernel)
theorem box5_25 : Contact.GridCertificate 132104 25 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2380,1499,2564,38,3814680,2704018179872⟩,
    ⟨2171,1509,2367,32,4326360,2548468148782⟩,
    ⟨2021,1516,2306,28,5349720,2659221451206⟩]) (by decide +kernel)
theorem box3_24 : Contact.GridCertificate 132104 24 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12911,213,3992814,1800921151216574⟩,
    ⟨11000,8800,13075,184,4814748,2419928166815949⟩]) (by decide +kernel)
theorem box3_32 : Contact.GridCertificate 132104 32 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨8956,6717,10598,136,5234590,1003809271341525⟩,
    ⟨8401,6721,10017,110,6241340,1038896882419358⟩]) (by decide +kernel)
theorem box6_36 : Contact.GridCertificate 132104 36 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1848,1284,2104,22,6122964,1839395420564⟩,
    ⟨1720,1290,1954,17,7489608,1875701512563⟩]) (by decide +kernel)
theorem box7_35 : Contact.GridCertificate 132104 35 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1448,1006,1636,17,6056904,703887453244⟩,
    ⟨1349,1012,1517,13,7489608,716507805404⟩]) (by decide +kernel)
theorem box4_26 : Contact.GridCertificate 132104 26 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3648,2535,4209,62,4392420,20297811430626⟩,
    ⟨3390,2542,3943,49,5349720,20796846193623⟩]) (by decide +kernel)
theorem box5_31 : Contact.GridCertificate 132104 31 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1733,1204,1973,24,5257692,1218805569554⟩,
    ⟨1611,1208,1849,19,6419664,1245491071548⟩]) (by decide +kernel)
theorem box4_36 : Contact.GridCertificate 132104 36 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2415,1811,2798,31,5944640,5964505615264⟩,
    ⟨2415,1811,2788,26,7132960,6800273394739⟩]) (by decide +kernel)
theorem box5_35 : Contact.GridCertificate 132104 35 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1527,1061,1737,19,5878580,799498305728⟩,
    ⟨1419,1064,1623,15,7132960,814283485523⟩]) (by decide +kernel)
theorem box3_45 : Contact.GridCertificate 132104 45 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨5914,4731,7386,64,8559552,346124777304202⟩]) (by decide +kernel)
theorem box3_39 : Contact.GridCertificate 132104 39 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6850,5480,8583,85,7489608,553623451358733⟩]) (by decide +kernel)
theorem box4_39 : Contact.GridCertificate 132104 39 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2086,1669,2540,24,7667932,4789624700864⟩]) (by decide +kernel)
end Aster71.Biv
end
end UnitGrid02

section UnitGrid03
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box3_15 : Contact.GridCertificate 132104 15 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,6930,11611,295,2058552,703564449672390⟩,
    ⟨11000,6930,11763,297,2135304,723421509571865⟩,
    ⟨11000,7645,11874,287,2288808,946275565650130⟩,
    ⟨11000,7645,12201,277,2595816,1039721121606894⟩,
    ⟨11000,8250,12341,257,2902824,1344377224582474⟩,
    ⟨11000,8250,12635,249,3209832,1459251086362512⟩]) (by decide +kernel)
theorem box8_29 : Contact.GridCertificate 132104 29 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1722,964,1765,21,4177293,690348341314⟩,
    ⟨1553,978,1597,18,4523107,613118799039⟩,
    ⟨1553,978,1628,17,5214734,668928649238⟩,
    ⟨1329,997,1475,14,6597988,619372548874⟩]) (by decide +kernel)
theorem box7_28 : Contact.GridCertificate 132104 28 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨2003,1262,2130,27,4334855,1612495921273⟩,
    ⟨1833,1274,1982,23,4970350,1533549513042⟩,
    ⟨1710,1282,1938,20,6241340,1616676297113⟩]) (by decide +kernel)
theorem box7_32 : Contact.GridCertificate 132104 32 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1742,1097,1855,21,4909539,1001657400453⟩,
    ⟨1592,1106,1726,18,5591238,949647077619⟩,
    ⟨1483,1112,1652,15,6954636,982401774758⟩]) (by decide +kernel)
theorem box8_31 : Contact.GridCertificate 132104 31 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1448,912,1520,17,4810449,484210170429⟩,
    ⟨1448,912,1517,15,5525178,525130899243⟩,
    ⟨1325,921,1459,13,6954636,536251016145⟩]) (by decide +kernel)
theorem box3_25 : Contact.GridCertificate 132104 25 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12880,204,4148036,1857781272546144⟩,
    ⟨10859,8687,12899,175,4993072,2372985994188123⟩]) (by decide +kernel)
theorem box3_28 : Contact.GridCertificate 132104 28 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨10286,7714,12128,175,4613702,1562137061782357⟩,
    ⟨9649,7719,11467,141,5528044,1619677685322749⟩]) (by decide +kernel)
theorem box6_35 : Contact.GridCertificate 132104 35 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1904,1323,2159,23,5967742,2027286680037⟩,
    ⟨1771,1328,2016,18,7311284,2069811268497⟩]) (by decide +kernel)
theorem box7_34 : Contact.GridCertificate 132104 34 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1492,1037,1645,17,5901682,761946255895⟩,
    ⟨1391,1043,1577,14,7311284,797973729379⟩]) (by decide +kernel)
theorem box4_25 : Contact.GridCertificate 132104 25 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3800,2641,4362,66,4237198,23158573356690⟩,
    ⟨3532,2649,4116,53,5171396,23855042057247⟩]) (by decide +kernel)
theorem box5_30 : Contact.GridCertificate 132104 30 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1793,1246,2022,25,5102470,1355119607931⟩,
    ⟨1667,1250,1905,20,6241340,1391943335358⟩]) (by decide +kernel)
theorem box4_35 : Contact.GridCertificate 132104 35 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2487,1865,2891,33,5789418,6577967239183⟩,
    ⟨2487,1865,2895,28,6954636,7513577963549⟩]) (by decide +kernel)
theorem box5_34 : Contact.GridCertificate 132104 34 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1573,1093,1787,20,5723358,881506619332⟩,
    ⟨1463,1097,1680,16,6954636,903448852848⟩]) (by decide +kernel)
theorem box3_44 : Contact.GridCertificate 132104 44 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6053,4842,7567,67,8381228,372904733883303⟩]) (by decide +kernel)
theorem box3_38 : Contact.GridCertificate 132104 38 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7036,5629,8844,90,7311284,604579918677523⟩]) (by decide +kernel)
theorem box4_38 : Contact.GridCertificate 132104 38 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2144,1715,2649,26,7489608,5306718687749⟩]) (by decide +kernel)
end Aster71.Biv
end
end UnitGrid03

section UnitGrid04
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box9_30 : Contact.GridCertificate 132104 30 9 65000000000000000 :=
  tight_grid_sound (xs:=[
    ⟨4343,2345,4364,49,4150539,27126950115598⟩,
    ⟨4841,2711,4898,54,4337479,46421612679872⟩,
    ⟨4373,2755,4521,49,4711359,41841527273775⟩,
    ⟨4373,2755,4649,47,5459118,46118907089736⟩,
    ⟨4015,2790,4367,41,6206877,44390071462800⟩,
    ⟨3753,2815,4148,36,6954636,43535672891962⟩]) (by decide +kernel)
theorem box8_30 : Contact.GridCertificate 132104 30 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1663,931,1714,20,4315189,614536362175⟩,
    ⟨1499,944,1545,17,4666778,543440699698⟩,
    ⟨1499,944,1573,16,5369956,592635677111⟩,
    ⟨1373,954,1520,14,6776312,608361301481⟩]) (by decide +kernel)
theorem box7_29 : Contact.GridCertificate 132104 29 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1930,1216,2045,25,4478526,1416441921102⟩,
    ⟨1766,1227,1893,21,5125572,1344333959300⟩,
    ⟨1647,1235,1836,18,6419664,1408145141587⟩]) (by decide +kernel)
theorem box4_19 : Contact.GridCertificate 132104 19 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨5572,3510,6072,119,2908073,63875762983838⟩,
    ⟨5076,3528,5643,102,3305866,60103245291415⟩,
    ⟨4721,3541,5489,88,4101452,62902990213028⟩]) (by decide +kernel)
theorem box8_32 : Contact.GridCertificate 132104 32 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1400,882,1470,16,4954120,431560259576⟩,
    ⟨1281,890,1381,14,5680400,411852475750⟩,
    ⟨1196,897,1342,12,7132960,432918747976⟩]) (by decide +kernel)
theorem box3_26 : Contact.GridCertificate 132104 26 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,13015,202,4303258,1929050459589450⟩,
    ⟨10424,8339,12372,162,5171396,2078040700276855⟩]) (by decide +kernel)
theorem box3_19 : Contact.GridCertificate 132104 19 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12854,260,3216704,1499468306981921⟩,
    ⟨11000,8800,13123,227,3923128,2024656331300598⟩]) (by decide +kernel)
theorem box6_37 : Contact.GridCertificate 132104 37 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1796,1248,2050,21,6278186,1676346658944⟩,
    ⟨1671,1253,1892,16,7667932,1699973169451⟩]) (by decide +kernel)
theorem box6_30 : Contact.GridCertificate 132104 30 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2237,1555,2543,31,5191632,3495453410783⟩,
    ⟨2083,1562,2372,24,6419664,3575269919878⟩]) (by decide +kernel)
theorem box4_27 : Contact.GridCertificate 132104 27 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3507,2437,4056,58,4547642,17847678423700⟩,
    ⟨3257,2443,3767,45,5528044,18170061092168⟩]) (by decide +kernel)
theorem box5_32 : Contact.GridCertificate 132104 32 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1675,1164,1886,22,5412914,1078468425977⟩,
    ⟨1558,1168,1792,18,6597988,1114028828419⟩]) (by decide +kernel)
theorem box4_37 : Contact.GridCertificate 132104 37 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2347,1760,2703,29,6099862,5411181517401⟩,
    ⟨2347,1760,2724,25,7311284,6209213266234⟩]) (by decide +kernel)
theorem box5_36 : Contact.GridCertificate 132104 36 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1482,1030,1686,18,6033802,724067896785⟩,
    ⟨1377,1033,1565,14,7311284,734772381726⟩]) (by decide +kernel)
theorem box3_35 : Contact.GridCertificate 132104 35 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7659,6127,9606,105,6776312,791258631633867⟩]) (by decide +kernel)
theorem box3_40 : Contact.GridCertificate 132104 40 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6674,5339,8365,81,7667932,509659670159145⟩]) (by decide +kernel)
theorem box4_40 : Contact.GridCertificate 132104 40 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2033,1626,2482,23,7846256,4414379146820⟩]) (by decide +kernel)
end Aster71.Biv
end
end UnitGrid04

section UnitGrid05
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box4_18 : Contact.GridCertificate 132104 18 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨5900,3717,6259,130,2571281,73280242803654⟩,
    ⟨5900,3717,6317,125,2764402,77128129734521⟩,
    ⟨5377,3737,5880,108,3150644,72484439751019⟩,
    ⟨5003,3752,5574,95,3536886,70300038924161⟩,
    ⟨5003,3752,5644,89,3923128,76219704710058⟩]) (by decide +kernel)
theorem box5_21 : Contact.GridCertificate 132104 21 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2859,1801,3012,53,3007258,4765568998967⟩,
    ⟨2859,1801,3002,49,3239996,4994034535556⟩,
    ⟨2612,1815,2857,45,3705472,4759722028941⟩,
    ⟨2433,1825,2787,39,4636424,5003833506996⟩]) (by decide +kernel)
theorem box7_30 : Contact.GridCertificate 132104 30 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1862,1173,1991,24,4622197,1260395995033⟩,
    ⟨1704,1184,1836,20,5280794,1192811298459⟩,
    ⟨1588,1191,1774,17,6597988,1244237137044⟩]) (by decide +kernel)
theorem box6_25 : Contact.GridCertificate 132104 25 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2965,1868,3158,45,3859261,6870806788071⟩,
    ⟨2711,1884,2956,39,4415522,6554596176403⟩,
    ⟨2528,1896,2893,34,5528044,6925987959590⟩]) (by decide +kernel)
theorem box8_33 : Contact.GridCertificate 132104 33 8 (Raw.primary.price 8) :=
  tight_grid_sound (xs:=[
    ⟨1356,854,1420,15,5097791,385600089413⟩,
    ⟨1241,862,1330,13,5835622,368357781873⟩,
    ⟨1158,868,1283,11,7311284,383783642850⟩]) (by decide +kernel)
theorem box3_27 : Contact.GridCertificate 132104 27 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨10681,8011,12624,189,4458480,1766459905115639⟩,
    ⟨10021,8017,11904,151,5349720,1830138355475768⟩]) (by decide +kernel)
theorem box3_20 : Contact.GridCertificate 132104 20 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12826,247,3371926,1556603349341016⟩,
    ⟨11000,8800,13115,217,4101452,2103794274802401⟩]) (by decide +kernel)
theorem box6_38 : Contact.GridCertificate 132104 38 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨1747,1214,1996,20,6433408,1530257815439⟩,
    ⟨1625,1219,1829,15,7846256,1545024485852⟩]) (by decide +kernel)
theorem box6_31 : Contact.GridCertificate 132104 31 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2161,1502,2452,29,5346854,3104566975288⟩,
    ⟨2012,1509,2309,23,6597988,3196512924092⟩]) (by decide +kernel)
theorem box4_28 : Contact.GridCertificate 132104 28 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3376,2346,3902,54,4702864,15731362452793⟩,
    ⟨3136,2352,3661,43,5706368,16106381791663⟩]) (by decide +kernel)
theorem box4_31 : Contact.GridCertificate 132104 31 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2820,2115,3253,41,5168530,9845893973265⟩,
    ⟨2820,2115,3274,35,6241340,11325504976777⟩]) (by decide +kernel)
theorem box5_26 : Contact.GridCertificate 132104 26 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2084,1448,2355,33,4481582,2246373603124⟩,
    ⟨1939,1454,2212,26,5528044,2312128325792⟩]) (by decide +kernel)
theorem box5_37 : Contact.GridCertificate 132104 37 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1441,1001,1636,17,6189024,658354431900⟩,
    ⟨1339,1004,1508,13,7489608,666355169541⟩]) (by decide +kernel)
theorem box5_38 : Contact.GridCertificate 132104 38 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1402,974,1585,16,6344246,599499527653⟩,
    ⟨1302,976,1498,13,7667932,614181159833⟩]) (by decide +kernel)
theorem box3_41 : Contact.GridCertificate 132104 41 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6508,5206,8145,77,7846256,469865187116987⟩]) (by decide +kernel)
theorem box4_41 : Contact.GridCertificate 132104 41 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1981,1585,2423,22,8024580,4069579080856⟩]) (by decide +kernel)
end Aster71.Biv
end
end UnitGrid05

section UnitGrid06
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Biv
theorem box7_27 : Contact.GridCertificate 132104 27 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨2311,1294,2382,31,3879212,2052518978090⟩,
    ⟨2081,1311,2167,27,4191184,1827761552596⟩,
    ⟨1905,1324,2041,24,4815128,1741787746643⟩,
    ⟨1777,1333,1999,21,6063016,1837499085595⟩]) (by decide +kernel)
theorem box6_24 : Contact.GridCertificate 132104 24 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨3096,1950,3215,48,3443235,7540246623888⟩,
    ⟨3096,1950,3267,47,3715590,7964414922350⟩,
    ⟨2832,1968,3084,42,4260300,7599156869663⟩,
    ⟨2640,1980,3000,36,5349720,7999303242151⟩]) (by decide +kernel)
theorem box7_31 : Contact.GridCertificate 132104 31 7 (Raw.primary.price 7) :=
  tight_grid_sound (xs:=[
    ⟨1800,1134,1907,22,4765868,1116831775785⟩,
    ⟨1646,1144,1781,19,5436016,1063709005669⟩,
    ⟨1534,1150,1713,16,6776312,1103882650191⟩]) (by decide +kernel)
theorem box6_26 : Contact.GridCertificate 132104 26 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2846,1793,3065,43,4002932,6022406322367⟩,
    ⟨2602,1808,2831,36,4570744,5698376122538⟩,
    ⟨2424,1818,2751,31,5706368,5969818721489⟩]) (by decide +kernel)
theorem box4_21 : Contact.GridCertificate 132104 21 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨4566,3173,5049,93,3195415,38665252816934⟩,
    ⟨4566,3173,5072,84,3616310,42155028445792⟩,
    ⟨4246,3184,4935,73,4458100,44005852510985⟩]) (by decide +kernel)
theorem box5_22 : Contact.GridCertificate 132104 22 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2723,1715,2942,49,3383667,4269022492279⟩,
    ⟨2485,1727,2713,41,3860694,4014708935287⟩,
    ⟨2315,1736,2628,35,4814748,4200527542970⟩]) (by decide +kernel)
theorem box3_21 : Contact.GridCertificate 132104 21 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨11000,8250,12796,235,3527148,1613791856560449⟩,
    ⟨11000,8800,13112,208,4279776,2183497586486270⟩]) (by decide +kernel)
theorem box3_29 : Contact.GridCertificate 132104 29 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨9918,7438,11653,162,4768924,1386496618333664⟩,
    ⟨9304,7443,11130,134,5706368,1444214867097996⟩]) (by decide +kernel)
theorem box6_32 : Contact.GridCertificate 132104 32 6 (Raw.primary.price 6) :=
  tight_grid_sound (xs:=[
    ⟨2091,1453,2361,27,5502076,2766885537858⟩,
    ⟨1947,1460,2204,21,6776312,2837976744117⟩]) (by decide +kernel)
theorem box4_29 : Contact.GridCertificate 132104 29 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨3024,2268,3500,47,4858086,12409562209292⟩,
    ⟨3024,2268,3521,40,5884692,14271299429520⟩]) (by decide +kernel)
theorem box4_32 : Contact.GridCertificate 132104 32 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨2729,2047,3163,39,5323752,8879839485691⟩,
    ⟨2729,2047,3170,33,6419664,10178927663093⟩]) (by decide +kernel)
theorem box5_27 : Contact.GridCertificate 132104 27 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨2002,1391,2272,31,4636804,1969522198624⟩,
    ⟨1863,1397,2117,24,5706368,2016718713464⟩]) (by decide +kernel)
theorem box5_33 : Contact.GridCertificate 132104 33 5 (Raw.primary.price 5) :=
  grid_sound (xs:=[
    ⟨1623,1128,1836,21,5568136,974626127890⟩,
    ⟨1508,1131,1736,17,6776312,1001158645495⟩]) (by decide +kernel)
theorem box3_36 : Contact.GridCertificate 132104 36 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨7439,5951,9355,100,6954636,722452730344789⟩]) (by decide +kernel)
theorem box3_42 : Contact.GridCertificate 132104 42 3 (Raw.primary.price 3) :=
  grid_sound (xs:=[
    ⟨6348,5078,7971,74,8024580,435237552923085⟩]) (by decide +kernel)
theorem box4_42 : Contact.GridCertificate 132104 42 4 (Raw.primary.price 4) :=
  grid_sound (xs:=[
    ⟨1933,1546,2363,21,8202904,3753376732789⟩]) (by decide +kernel)
end Aster71.Biv
end
end UnitGrid06

section UnitMapleBridge
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Contact
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
  grid : GridCertificate 132104 b u 65000000000000000
  twin : TwinPlan b u (openingPrice b u) 160 67
  moves : ∃ W V Z₁, Trimmed W 160 67 ∧ Trimmed V 0 0 ∧ Trimmed Z₁ 0 0 ∧ followCheck b u W V Z₁ = true

private theorem threeLarge {e v : ℕ} (h : v=3) (hl : 20≤e) (hh : e≤22) :
    GridCertificate 132104 e v (primary.price v) := by
  subst v
  interval_cases e
  · exact box3_20
  · exact box3_21
  · exact box3_22

theorem Bridge15.reject (src : Source ρ fam R E) (fit : Fits fam 132104)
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

end Aster71.Contact
end
end UnitMapleBridge

section UnitBridgeStep7
set_option autoImplicit false
set_option maxHeartbeats 34000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.Tests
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
end Aster71.Tests
end
end UnitBridgeStep7
