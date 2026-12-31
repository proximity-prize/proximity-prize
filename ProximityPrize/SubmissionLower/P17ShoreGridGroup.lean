import ProximityPrize.SubmissionLower.P16BevelTangent
import ProximityPrize.SubmissionLower.P16BevelPoint
import ProximityPrize.SubmissionLower.P16QuinticRelation
import ProximityPrize.SubmissionLower.P17TaxRankGroup
import ProximityPrize.SubmissionLower.P16EarlyStep9
import ProximityPrize.SubmissionLower.P17Slateord9_17Group
import ProximityPrize.SubmissionLower.P17LeadBoundGroup
import ProximityPrize.SubmissionLower.P17LeadFlightGroup
import ProximityPrize.SubmissionLower.P17Vale6x11Group
import ProximityPrize.SubmissionLower.P17DualPanel7x17Group

section PartP16ShoreGrid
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
  decide (Tests.Below b u (295+b) (128+u) n) && tight_schedule d b u n (d*b) xs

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
  tall : Below b u (295+b) (128+u) n
  supply : ∀ L : ℕ,d*b ≤ L → L ≤ (b+u)*178305 →
     ∀ r : ℕ,b ≤ r → r ≤ b+u →
      RidgeSupply d b u n r L ∨ Biv.tight_usable d b u n L

theorem ridge_reject (g : Source ρ fam R E) (h : Rich fam jets R H n)
    (hh : RidgeGrid d H.totalDegree (Raw.index H) n)
    (hd : d ≤ 132140) (hf : Fits fam d) : False := by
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

theorem split_ridge {ts : List Step} (tall : Tests.Below b u (295+b) (128+u) n)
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
    n+295+W.price (if U=0 then 128-u else U)<target) &&
  limits W (fun e v => decide ((A=0 ∨ Below e v (295+e) (128+v) (W.price v)) ∧
    graphI e v (W.price v) true))


def graphCeiling (e v : ℕ) :=
  let s := graphSpeed e v
  let t := v-2
  let n := 6*s*t^2 - 3*t^3
  let m := if v=5 then 4*s*t^2+(2*t-1)*(4*s*t) - (2*t-1)*(3*t^2) else 0
  (569560000000000*180*max n m + Tests.fee e v e v + 719) / 720

def extraStep (b u floor n : ℕ) (W V : Trial) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧ n+295+W.price (128-u)<target) &&
  limits V (fun e v => decide (graphI e v (V.price v) true)) &&
  limits W (fun e v => decide (graphI e v (W.price v) true ∨
    (graphI e v (graphCeiling e v) true ∧ V.r ≤ b+e ∧ V.t ≤ u+v ∧
     Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     n+graphCeiling e v+295+V.price (128-u-v)<target)))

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
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 295) _) h₄)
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

theorem Rise.sound (src : Source ρ fam R E) (fit : Fits fam 132140)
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
  ∃ n, Rise b u n ∧ (GridCertificate 132140 b u n ∨ RidgeGrid 132140 b u n)

theorem RidgeCase.reject (src : Source ρ fam R E) (fit : Fits fam 132140)
    (h : Rich fam jets R H (openingPrice H.totalDegree (Raw.index H)))
    (d : RidgeCase H.totalDegree (Raw.index H)) : False := by
  obtain ⟨_,r,hg⟩ := d
  rcases hg with hm|hm
  · exact grid_reject src (r.sound src fit h) hm le_rfl fit
  exact ridge_reject src (r.sound src fit h) hm le_rfl fit

end Pine71.Contact
end
end UnitUplandStep
end PartP16ShoreGrid

section PartP16FenceGrid5
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate6at40 : GridCertificate 132140 40 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1684,1147,1806,17,6241734,1186157988809⟩,⟨1538,1152,1701,14,7712714,1198954242869⟩,⟨1538,1152,1716,13,8202030,1298872397673⟩]) (by decide +kernel)

theorem gate6at41 : GridCertificate 132140 41 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1621,1119,1740,16,6419936,1071498904928⟩,⟨1499,1123,1652,13,8060118,1115594586688⟩,⟨1499,1123,1668,12,8380335,1217511230332⟩]) (by decide +kernel)

theorem gate6at42 : GridCertificate 132140 42 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1561,1092,1678,15,6646500,973977024835⟩,⟨1462,1095,1607,12,8509250,1047919154933⟩,⟨1462,1095,1624,11,8558640,1152763194350⟩]) (by decide +kernel)

theorem gate6at43 : GridCertificate 132140 43 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1523,1065,1629,14,6880361,901950318071⟩,⟨1426,1068,1601,12,8736945,979773416934⟩]) (by decide +kernel)

theorem gate6at44 : GridCertificate 132140 44 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1526,1039,1644,14,7055897,872607894541⟩,⟨1392,1043,1545,11,8915250,910715083920⟩]) (by decide +kernel)

theorem gate6at45 : GridCertificate 132140 45 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1453,1016,1564,13,7237190,776142749266⟩,⟨1360,1019,1495,10,9093555,859061409051⟩]) (by decide +kernel)

theorem gate6at46 : GridCertificate 132140 46 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1456,992,1580,13,7437104,754173652536⟩,⟨1330,996,1482,10,9271860,797005828414⟩]) (by decide +kernel)

theorem gate6at47 : GridCertificate 132140 47 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1389,971,1501,12,7620371,673077933656⟩,⟨1300,974,1431,9,9450165,755719120018⟩]) (by decide +kernel)

theorem gate6at48 : GridCertificate 132140 48 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1298,907,1406,11,7856225,523211262868⟩,⟨1272,953,1421,9,9628470,705617571833⟩]) (by decide +kernel)

theorem gate6at49 : GridCertificate 132140 49 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1330,930,1442,11,8086809,591230787526⟩,⟨1246,933,1372,8,9806775,677080430293⟩]) (by decide +kernel)

theorem gate6at50 : GridCertificate 132140 50 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1336,910,1456,11,8252670,576445536581⟩,⟨1219,913,1358,8,9985080,627690886942⟩]) (by decide +kernel)

theorem gate6at51 : GridCertificate 132140 51 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1276,892,1385,10,8626125,524074203415⟩,⟨1276,892,1390,9,9833134,575089410814⟩,⟨1195,895,1343,8,10163385,582893064767⟩]) (by decide +kernel)

theorem gate6at52 : GridCertificate 132140 52 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1252,875,1372,10,8672186,490115969420⟩,⟨1252,875,1375,9,9847886,535459628690⟩,⟨1171,877,1325,8,10341690,537779586465⟩]) (by decide +kernel)

theorem gate6at53 : GridCertificate 132140 53 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1227,858,1317,9,8991974,459722497447⟩,⟨1148,860,1264,8,10241902,457852019372⟩,⟨1148,860,1269,7,10519995,514200602476⟩]) (by decide +kernel)

theorem gate6at54 : GridCertificate 132140 54 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1203,841,1313,9,9233804,435915168962⟩,⟨1203,841,1316,8,10632176,481412322868⟩,⟨1126,843,1270,7,10698300,491429078548⟩]) (by decide +kernel)

theorem gate6at55 : GridCertificate 132140 55 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1127,787,1214,8,9449745,337207886120⟩,⟨1180,825,1309,8,10806654,454403000040⟩,⟨1104,827,1200,6,10876605,461296825733⟩]) (by decide +kernel)

theorem gate6at56 : GridCertificate 132140 56 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1159,810,1243,8,9611283,382937497291⟩,⟨1084,812,1191,7,11054910,384717816735⟩]) (by decide +kernel)

theorem gate6at57 : GridCertificate 132140 57 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1138,795,1242,8,9901999,366207013103⟩,⟨1064,797,1189,7,11233215,366927829806⟩]) (by decide +kernel)

theorem gate6at58 : GridCertificate 132140 58 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1118,781,1232,8,9958049,344748202087⟩,⟨1118,781,1231,7,11411520,382244556607⟩]) (by decide +kernel)

theorem gate7at26 : GridCertificate 132140 26 7 65000000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5980,3479,6084,83,3533758,94999535531447⟩,⟨6063,3582,6169,82,3647140,105641095404594⟩,⟨5456,3370,5608,71,3971961,80362819245195⟩,⟨5840,3848,6133,73,4492953,131953062864099⟩,⟨5683,4028,6139,67,5272226,155482276260270⟩,⟨5604,4101,6143,63,5816447,169505151532769⟩,⟨5562,4220,6098,60,5884065,184053280754207⟩]) (by decide +kernel)

theorem gate7at27 : GridCertificate 132140 27 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2170,1301,2216,29,3778178,1811418596652⟩,⟨2113,1305,2173,27,4111873,1822726474972⟩,⟨2020,1312,2120,25,4610867,1827788071131⟩,⟨1889,1322,2031,22,5376388,1825665261081⟩,⟨1775,1330,1937,18,6062370,1903979246162⟩]) (by decide +kernel)

theorem gate7at28 : GridCertificate 132140 28 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2089,1252,2141,27,3989053,1605625629715⟩,⟨1944,1263,2016,24,4419693,1526771150134⟩,⟨1818,1271,1919,21,5095561,1503996404793⟩,⟨1818,1271,1964,19,6173510,1716045264774⟩,⟨1707,1279,1868,17,6240675,1663852607979⟩]) (by decide +kernel)

theorem gate7at29 : GridCertificate 132140 29 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1988,1209,2045,25,4179940,1398878660847⟩,⟨1860,1207,1937,22,4719556,1330303275106⟩,⟨1752,1225,1857,19,5556688,1374947865903⟩,⟨1644,1232,1827,17,6418980,1444780618425⟩]) (by decide +kernel)

theorem gate7at30 : GridCertificate 132140 30 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1868,1170,1928,23,4340060,1190824025787⟩,⟨1808,1174,1896,21,4937817,1227008394528⟩,⟨1690,1182,1809,18,5861030,1237660518551⟩,⟨1690,1182,1823,17,6413867,1317131604115⟩,⟨1586,1188,1765,16,6597285,1279354936871⟩]) (by decide +kernel)

theorem gate7at31 : GridCertificate 132140 31 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1766,1098,1824,21,4534327,961099544004⟩,⟨1704,1137,1791,19,5218792,1065684226459⟩,⟨1632,1141,1771,17,6278130,1131532549285⟩,⟨1532,1148,1676,15,6775590,1095447411362⟩]) (by decide +kernel)

theorem gate7at32 : GridCertificate 132140 32 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1721,1086,1786,20,4738543,921961785443⟩,⟨1579,1104,1669,17,5538121,907450615392⟩,⟨1482,1110,1636,15,6827200,955686260327⟩,⟨1482,1110,1649,14,6953895,1026767812587⟩]) (by decide +kernel)

theorem gate7at33 : GridCertificate 132140 33 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1680,1060,1752,19,4976740,864494940708⟩,⟨1528,1068,1629,16,5886106,829729842121⟩,⟨1434,1074,1565,13,7132200,887322553037⟩]) (by decide +kernel)

theorem gate7at34 : GridCertificate 132140 34 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1627,1027,1699,18,5127386,776352780910⟩,⟨1480,1035,1580,15,6137746,752211676568⟩,⟨1390,1041,1520,12,7310505,817957372704⟩]) (by decide +kernel)

theorem gate7at35 : GridCertificate 132140 35 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1496,957,1563,16,5350554,586320550983⟩,⟨1436,1004,1537,14,6471902,690836113772⟩,⟨1436,1004,1546,13,7180961,741697731106⟩,⟨1347,1009,1495,12,7488810,730150874685⟩]) (by decide +kernel)

theorem gate7at36 : GridCertificate 132140 36 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1494,970,1575,16,5502445,616619383626⟩,⟨1395,975,1490,13,6770008,633226409556⟩,⟨1308,980,1436,12,7495188,618866725584⟩,⟨1308,980,1446,11,7667115,673078994075⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid5

section PartP16FenceMode
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Credits
open MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Layers Census Koala73.Protocol
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {E : Type} [Field E] {b u i j m n a w q r t z l v : ℕ}
  {F G D : MvPolynomial Coord E} {f : Family} {y : K → Coord → E}
open Raw Tests Contact
variable {k : Type} [Field k] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP E 2130706433] [Infinite E]
  {R H : MvPolynomial Coord (Polynomial k)} {ls : List Line} {L : Line}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)


variable {P Q : MvPolynomial Coord (Polynomial k)}
local notation "ix" => Raw.index

variable {ρ : K →+* k} [CharP k 2130706433]
local notation "jets" => fieldJet E ρ f

variable {W V : Trial} {A U B J p d e x : ℕ}

open Swell

inductive Mode (b u : ℕ) : Prop
  | viaGraph (h : graphI b u (purse b u) true)
  | viaSolo (h : Solo b u (income b u))
  | viaGrid (h : GridCertificate 132140 b u 65000000000000000) (he : 65000000000000000 ≤ income b u)
  | dual (s : Special b u) (hp : Affine.extraIncome b u ≤ purse b u)
  | river (r : RillPlan b u)
  | lead (r : LeadPlan b u)
  | closed (h₅ : u≠5) (r : ClosedPlan b u)
  | crown (h₅ : u≠5) (hp : Harvest.budget b u ≤ purse b u) (r : CrownPlan b u)
  | pear (h₅ : u≠5) (hp : Pear.budget b u ≤ purse b u) (r : PearPlan b u)

variable {D : Polynomial k} {S : Banner.Axis k}

theorem Mode.finish (mode : Mode H.totalDegree (ix H)) (τ : Swell.Trace ρ f D S)
    (src : Source ρ f R E) (hw : Winner f jets R H) : False := by
  obtain ⟨tab⟩ := src.table
  have g : Inlet ρ f R E := ⟨src.seed,src.fits,src.table⟩
  have hh := hw.toPrimeCase
  have hu := hw.height
  cases mode with
  | viaGraph h =>
    exact hw.rich.not_ge (hh.toRich.graph tab src.seed (graph_sound h) (fun _ => rfl))
  | viaSolo h => exact h.reject src hh.toRich src.fits τ
  | viaGrid h he =>
    exact Summit.use (Summit.grid h) src rfl rfl ⟨hh.toAtom,hh.full,he.trans_lt hh.large⟩
  | dual s hp => exact closeSpecial τ src src.fits hh s (hp.trans_lt hw.rich)
  | river r => exact τ.haltLane g hh hu r
  | lead r => exact τ.haltLead g hh hu r
  | closed h₅ r => exact τ.haltClosed g hh hu h₅ r
  | crown h₅ hp r => exact τ.haltCrown g hh hu (hp.trans_lt hw.rich) h₅ r
  | pear h₅ hp r => exact τ.haltPear g hh hu (hp.trans_lt hw.rich) h₅ r

end Pine71.Credits
end
end PartP16FenceMode

section PartP16FenceGrid0
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate3at15 : GridCertificate 132140 15 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5312,3355,5582,142,2035926,38128071537537⟩,⟨5876,3819,6154,149,2133413,62783294586557⟩,⟨5790,3815,6209,149,2285779,64038745703822⟩,⟨5741,3965,6151,135,2513404,73575871261562⟩,⟨5626,4038,6173,128,2817110,80535599959770⟩,⟨5510,4132,6186,118,3209490,90763384851171⟩]) (by decide +kernel)

theorem gate3at16 : GridCertificate 132140 16 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5685,3695,6027,144,2230043,56896506969109⟩,⟨5528,3692,5908,134,2408780,57056699575136⟩,⟨5673,3969,6179,133,2660250,75606106116049⟩,⟨5591,4042,6160,121,3007498,84170390873562⟩,⟨5514,4135,6164,116,3241560,91690097492788⟩,⟨6710,5032,4976,0,3387795,211288799960169⟩]) (by decide +kernel)

theorem gate3at17 : GridCertificate 132140 17 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5548,3656,5909,133,2404763,56284913416520⟩,⟨5711,3945,6177,132,2635984,75173290831874⟩,⟨5654,4008,6175,121,2956458,83352081350539⟩,⟨5524,4142,6168,111,3388247,95834142612381⟩,⟨6710,5032,4977,0,3566100,221068010572224⟩]) (by decide +kernel)

theorem gate3at18 : GridCertificate 132140 18 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5482,3738,5896,120,2741211,63908370526571⟩,⟨5671,3968,6173,115,3095078,85013608916803⟩,⟨5523,4141,6155,105,3569160,100006874998771⟩,⟨6710,5032,4977,0,3744405,230776210981564⟩]) (by decide +kernel)

theorem gate3at19 : GridCertificate 132140 19 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5689,3981,6166,119,2948073,83302684421910⟩,⟨5598,4069,6165,109,3350808,93901242856832⟩,⟨5505,4128,6181,98,3911774,106410669531679⟩,⟨6709,5031,4976,0,3922710,240289948620115⟩]) (by decide +kernel)

theorem gate3at20 : GridCertificate 132140 20 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5540,3877,6052,111,3165389,79269504586894⟩,⟨5576,4081,6159,101,3649603,100593560913080⟩,⟨5498,4122,6189,97,3975810,107569893294876⟩,⟨5481,4159,6186,94,4101015,112518344453382⟩]) (by decide +kernel)

theorem gate3at21 : GridCertificate 132140 21 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5540,3877,6060,106,3336357,82722593032813⟩,⟨5564,4072,6178,97,3859994,104493524906083⟩,⟨5505,4128,6184,91,4230412,113889482272681⟩,⟨5569,4226,6096,82,4279320,126509405459232⟩]) (by decide +kernel)

theorem gate3at22 : GridCertificate 132140 22 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5625,3987,6188,103,3555609,95385406079523⟩,⟨5496,4121,6193,93,4160958,112060910229828⟩,⟨5433,4172,6203,87,4457625,122199206583493⟩]) (by decide +kernel)

theorem gate3at23 : GridCertificate 132140 23 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5610,4027,6186,99,3722197,100953509537296⟩,⟨5494,4119,6197,89,4367674,116560231693192⟩,⟨6667,5119,4946,0,4635930,287474089875560⟩]) (by decide +kernel)

theorem gate3at24 : GridCertificate 132140 24 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5589,4011,6205,95,3953587,104486146318992⟩,⟨5486,4113,6186,83,4688576,122887154066821⟩,⟨5470,4101,6210,81,4814235,125743048698649⟩]) (by decide +kernel)

theorem gate3at25 : GridCertificate 132140 25 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5582,4006,6192,91,4119464,107613473785380⟩,⟨5477,4106,6198,80,4914621,127123096127494⟩,⟨5434,4172,6202,78,4992540,134875952930078⟩]) (by decide +kernel)

theorem gate3at26 : GridCertificate 132140 26 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5587,3959,6236,88,4351522,109787800423817⟩,⟨5467,4100,6213,76,5170845,133352718103091⟩]) (by decide +kernel)

theorem gate3at27 : GridCertificate 132140 27 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5549,4011,6206,84,4562788,116470325249917⟩,⟨5429,4169,6206,73,5349150,143271181488527⟩]) (by decide +kernel)

theorem gate3at28 : GridCertificate 132140 28 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5536,4052,6198,81,4741757,122799803465980⟩,⟨5485,4113,6204,75,5251858,135946761974369⟩,⟨6665,5118,4946,0,5527455,337308042733979⟩]) (by decide +kernel)

theorem gate3at29 : GridCertificate 132140 29 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5607,3974,6210,84,4471779,114573207980795⟩,⟨5511,4083,6207,73,5361410,137209959554650⟩,⟨6665,5118,4946,0,5705760,347293150001095⟩]) (by decide +kernel)

theorem gate3at30 : GridCertificate 132140 30 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5597,4018,6194,81,4624100,120644065518046⟩,⟨5487,4114,6184,70,5586098,143663154547213⟩,⟨6664,5117,4946,0,5884065,357107510675104⟩]) (by decide +kernel)

theorem gate3at31 : GridCertificate 132140 31 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5558,3939,6166,78,4812558,117720900731614⟩,⟨5473,4104,6203,68,5836683,147786097870564⟩,⟨5428,4119,6206,66,6062370,153019271658426⟩]) (by decide +kernel)

theorem gate3at32 : GridCertificate 132140 32 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5603,3971,6214,76,4981416,125234508437090⟩,⟨5465,4098,6217,66,6076376,152193524632679⟩,⟨5435,4124,6225,64,6240675,159047095481907⟩]) (by decide +kernel)

theorem gate3at33 : GridCertificate 132140 33 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5596,3966,6223,74,5156859,128392627532603⟩,⟨5465,4097,6223,64,6291559,156820255544602⟩,⟨5431,4121,6229,62,6418980,163702637260287⟩]) (by decide +kernel)

theorem gate3at34 : GridCertificate 132140 34 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5566,3996,6207,72,5320080,133138157613399⟩,⟨5439,4127,6220,62,6549035,163987962926530⟩,⟨5946,4458,5739,36,6597285,237266370656954⟩]) (by decide +kernel)

theorem gate3at35 : GridCertificate 132140 35 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5562,3993,6212,70,5499646,136609189688360⟩,⟨5436,4125,6222,60,6775590,168896061059577⟩]) (by decide +kernel)

theorem gate3at36 : GridCertificate 132140 36 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5547,4032,6203,68,5672415,142992323834395⟩,⟨5435,4124,6223,58,6953895,174169596936865⟩]) (by decide +kernel)

theorem gate3at37 : GridCertificate 132140 37 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5532,4021,6192,66,5851844,145313727775109⟩,⟨5455,4089,6231,56,7132200,176849167411840⟩]) (by decide +kernel)

theorem gate3at38 : GridCertificate 132140 38 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5545,3980,6233,65,6035857,146282823818147⟩,⟨5450,4037,6263,55,7310505,176775739743990⟩]) (by decide +kernel)

theorem gate3at39 : GridCertificate 132140 39 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5533,4021,6220,63,6222377,153378212884742⟩,⟨5396,4143,6218,53,7488810,190802119061739⟩]) (by decide +kernel)

theorem gate3at40 : GridCertificate 132140 40 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5534,4022,6207,61,6394197,157177607158116⟩,⟨5446,4133,6209,56,7217014,180616331602832⟩,⟨6659,5114,4945,0,7667115,455906050461599⟩]) (by decide +kernel)

theorem gate3at41 : GridCertificate 132140 41 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5536,4002,6232,60,6577788,159357466459255⟩,⟨5469,4101,6214,54,7459770,183638157720070⟩,⟨5452,4088,6231,52,7845420,189597802447074⟩]) (by decide +kernel)

theorem gate3at42 : GridCertificate 132140 42 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5509,4032,6208,58,6799949,165664476775673⟩,⟨5465,4049,6245,53,7725853,183580899182087⟩,⟨5449,4037,6261,51,8023725,189682220484596⟩]) (by decide +kernel)

theorem gate3at43 : GridCertificate 132140 43 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5537,4003,6230,57,6930545,166970318469076⟩,⟨5464,4048,6246,52,7885796,186866063198136⟩,⟨5448,4036,6262,50,8202030,193209071486539⟩]) (by decide +kernel)

theorem gate3at44 : GridCertificate 132140 44 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5519,4039,6197,55,7125996,173845607350854⟩,⟨5452,4039,6257,51,8117343,190119241078731⟩,⟨5447,4084,6234,48,8380335,203915393406865⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid0

section PartP16FenceGrid1
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate3at45 : GridCertificate 132140 45 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5511,4033,6206,54,7314012,176874925142821⟩,⟨5453,4088,6228,49,8351676,200522853229360⟩,⟨5439,4078,6242,47,8558640,207892509068483⟩]) (by decide +kernel)

theorem gate3at46 : GridCertificate 132140 46 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5502,4027,6220,53,7529268,180374350949857⟩,⟨5456,4042,6252,48,8618879,200915865967079⟩,⟨5443,4033,6265,46,8736945,208503075587118⟩]) (by decide +kernel)

theorem gate3at47 : GridCertificate 132140 47 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5501,4026,6221,52,7685666,183581757877342⟩,⟨5456,4042,6252,47,8809738,204902923614558⟩,⟨5443,4032,6265,45,8915250,212703717912801⟩]) (by decide +kernel)

theorem gate3at48 : GridCertificate 132140 48 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5525,3994,6239,51,7846682,184709617190550⟩,⟨5456,4042,6251,46,9005258,208967647664819⟩,⟨5482,4110,6197,42,9093555,230438224370377⟩]) (by decide +kernel)

theorem gate3at49 : GridCertificate 132140 49 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5492,4019,6235,50,8081682,190700873488586⟩,⟨5449,4037,6257,45,9259416,213155278214619⟩,⟨6583,5113,4989,2,9271860,534141984922278⟩]) (by decide +kernel)

theorem gate3at50 : GridCertificate 132140 50 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5476,4057,6229,49,8271900,198282981385146⟩,⟨5433,4073,6245,44,9450165,221222906822189⟩]) (by decide +kernel)

theorem gate3at51 : GridCertificate 132140 51 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5477,4056,6228,48,8445047,201910243934255⟩,⟨5434,4073,6244,43,9628470,225903808380429⟩]) (by decide +kernel)

theorem gate3at52 : GridCertificate 132140 52 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5479,4058,6226,47,8618991,205962789917892⟩,⟨5436,4074,6242,42,9806775,230849820336938⟩]) (by decide +kernel)

theorem gate3at53 : GridCertificate 132140 53 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5480,4059,6225,46,8807827,210141290301382⟩,⟨5437,4075,6240,41,9985080,236012307830519⟩]) (by decide +kernel)

theorem gate3at54 : GridCertificate 132140 54 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5497,4023,6235,45,9006073,210741977590456⟩,⟨5437,4076,6239,40,10163385,241516619645590⟩]) (by decide +kernel)

theorem gate3at55 : GridCertificate 132140 55 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5482,4061,6221,44,9204130,218849470447293⟩,⟨5438,4076,6238,39,10341690,247142409541441⟩]) (by decide +kernel)

theorem gate3at56 : GridCertificate 132140 56 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5474,4006,6257,44,9378215,215137457455894⟩,⟨5442,4079,6233,38,10519995,253105994547275⟩]) (by decide +kernel)

theorem gate3at57 : GridCertificate 132140 57 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5479,4009,6252,43,9569972,219683582040158⟩,⟨5429,4070,6245,38,10698300,253199214450153⟩]) (by decide +kernel)

theorem gate3at58 : GridCertificate 132140 58 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5469,4051,6233,42,9753826,228450041776839⟩,⟨5433,4072,6241,37,10876605,259402562187903⟩]) (by decide +kernel)

theorem gate3at59 : GridCertificate 132140 59 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5450,4086,6212,41,9966686,236471977636460⟩,⟨5434,4073,6240,36,11054910,266096149814629⟩]) (by decide +kernel)

theorem gate3at60 : GridCertificate 132140 60 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5468,4001,6261,41,10131643,229504037589201⟩,⟨5443,4081,6229,35,11233215,273160109401456⟩]) (by decide +kernel)

theorem gate3at61 : GridCertificate 132140 61 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5477,4008,6251,40,10321903,234791470915576⟩,⟨5359,4114,6258,36,11411520,274887185370872⟩]) (by decide +kernel)

theorem gate3at62 : GridCertificate 132140 62 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5471,4053,6228,39,10508054,244591861911697⟩,⟨5790,4498,5790,23,11589825,394484323213156⟩]) (by decide +kernel)

theorem gate3at63 : GridCertificate 132140 63 3 6255000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5459,4093,6211,38,10754452,254741497318991⟩,⟨5449,4085,6222,36,11489591,267083576230369⟩,⟨5438,4077,6233,34,11768130,280883377741365⟩]) (by decide +kernel)

theorem gate4at18 : GridCertificate 132140 18 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5913,3653,6178,129,2456456,68626595848984⟩,⟨5092,3263,5340,107,2604287,42422102574446⟩,⟨5720,3819,6091,117,2831484,78421517293441⟩,⟨5708,3994,6144,109,3164673,93392614268811⟩,⟨5579,4083,6155,101,3629250,104320465671911⟩,⟨5535,4150,6142,94,3922710,113822192523903⟩]) (by decide +kernel)

theorem gate4at19 : GridCertificate 132140 19 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5883,3717,6199,123,2656405,74558928802409⟩,⟨5837,3846,6153,113,2896935,84067291582395⟩,⟨5697,3986,6160,108,3233725,94443316216352⟩,⟨5598,4097,6133,97,3716931,107873960416622⟩,⟨5544,4157,6135,91,4063736,117242838771572⟩,⟨6708,5030,4976,0,4101015,258502859335756⟩]) (by decide +kernel)

theorem gate4at20 : GridCertificate 132140 20 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5790,3814,6167,112,3003140,83677111735788⟩,⟨5540,3877,5995,101,3379440,87420321392097⟩,⟨5605,4051,6155,93,3918929,109959932960086⟩,⟨5548,4110,6175,88,4279320,119557869952714⟩]) (by decide +kernel)

theorem gate4at21 : GridCertificate 132140 21 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5769,3852,6191,107,3221234,89599150459009⟩,⟨5688,3980,6154,96,3664865,103307987795162⟩,⟨5538,4152,6139,87,4273257,121973630332230⟩,⟨6707,5029,4976,0,4457625,277732414834739⟩]) (by decide +kernel)

theorem gate4at22 : GridCertificate 132140 22 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5264,3514,5628,97,3202251,61907763693916⟩,⟨5677,3972,6167,98,3620176,101926471022791⟩,⟨5602,4049,6160,87,4216063,116576998228113⟩,⟨5510,4131,6183,83,4633558,127676667080535⟩,⟨6706,5028,4976,0,4635930,287267848154153⟩]) (by decide +kernel)

theorem gate4at23 : GridCertificate 132140 23 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5775,3856,6187,102,3369242,93343762809777⟩,⟨5685,3978,6159,92,3843074,107344049635252⟩,⟨5562,4070,6166,83,4508201,122985986302740⟩,⟨5521,4139,6165,81,4692137,130181887381464⟩,⟨5493,4168,6171,79,4814235,135236995558304⟩]) (by decide +kernel)

theorem gate4at24 : GridCertificate 132140 24 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5766,3851,6195,98,3542720,96466810474742⟩,⟨5664,3963,6174,88,4091918,111112674342019⟩,⟨5529,4145,6154,78,4840402,134428569234025⟩,⟨5508,4130,6171,76,4992540,137055118401246⟩]) (by decide +kernel)

theorem gate4at25 : GridCertificate 132140 25 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5747,3866,6187,94,3713751,100382873844435⟩,⟨5639,3997,6184,85,4304823,117150657053872⟩,⟨5505,4178,6157,74,5166216,143342982998075⟩,⟨6341,4755,4706,0,5170845,252918472558051⟩]) (by decide +kernel)

theorem gate4at26 : GridCertificate 132140 26 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5645,3849,6092,89,3891989,99969334391322⟩,⟨5586,4060,6178,82,4542533,124868952445568⟩,⟨5489,4116,6184,71,5349150,145121752212691⟩]) (by decide +kernel)

theorem gate4at27 : GridCertificate 132140 27 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5699,3937,6171,87,4069392,110902658750007⟩,⟨5590,4041,6170,77,4829061,129829846129075⟩,⟨5512,4134,6152,71,5365491,145061524795369⟩,⟨5496,4122,6174,69,5527455,148816710379129⟩]) (by decide +kernel)

theorem gate4at28 : GridCertificate 132140 28 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5725,3875,6194,84,4231893,111176142956969⟩,⟨5469,4227,6065,74,4982832,142767802765672⟩,⟨5460,4220,6148,70,5528860,153834136339495⟩,⟨5467,4225,6151,67,5705760,160164859114076⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid1

section PartP16FenceGrid2
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate4at29 : GridCertificate 132140 29 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5208,3525,5648,74,4417886,78680578784112⟩,⟨5567,4024,6182,72,5254735,136960268979319⟩,⟨5430,4071,6123,66,5877655,147419203856841⟩,⟨5430,4071,4032,0,5884065,152537384510395⟩]) (by decide +kernel)

theorem gate4at30 : GridCertificate 132140 30 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5603,3921,6111,78,4588047,117625339392941⟩,⟨5240,3929,5851,66,5494922,121408527073513⟩,⟨5240,3929,5920,61,6062370,133398535563752⟩]) (by decide +kernel)

theorem gate4at31 : GridCertificate 132140 31 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5416,3790,5921,73,4785037,106184434479468⟩,⟨5066,3798,5668,61,5800593,110771841655047⟩,⟨5066,3798,5728,60,6090358,115239418047533⟩,⟨5066,3798,5724,57,6240675,120098568230490⟩]) (by decide +kernel)

theorem gate4at32 : GridCertificate 132140 32 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5240,3667,5720,68,4959631,95736237243332⟩,⟨4900,3674,5497,57,6066818,100623799456005⟩,⟨4900,3674,3640,0,6418980,109410019724026⟩]) (by decide +kernel)

theorem gate4at33 : GridCertificate 132140 33 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5076,3552,5578,65,5136871,86773607427158⟩,⟨4747,3559,5329,53,6352310,91995565488025⟩,⟨4747,3559,5392,52,6597285,96209745414146⟩]) (by decide +kernel)

theorem gate4at34 : GridCertificate 132140 34 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4922,3444,5417,61,5345318,79189763276890⟩,⟨4602,3450,5203,50,6677658,84702545477428⟩,⟨4602,3450,5229,48,6775590,88748135480070⟩]) (by decide +kernel)

theorem gate4at35 : GridCertificate 132140 35 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4776,3342,5252,57,5552039,72365442843268⟩,⟨4466,3348,5074,47,6953895,78204511012051⟩]) (by decide +kernel)

theorem gate4at36 : GridCertificate 132140 36 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4639,3246,5140,55,5722310,66080507939241⟩,⟨4338,3252,4932,44,7132200,72032093238423⟩]) (by decide +kernel)

theorem gate4at37 : GridCertificate 132140 37 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4510,3156,4978,51,5951018,60887829772291⟩,⟨4216,3161,4801,41,7310505,66967719087315⟩]) (by decide +kernel)

theorem gate4at38 : GridCertificate 132140 38 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4334,3071,4805,48,6169183,55070649019605⟩,⟨4102,3075,4629,42,7077657,56237274693874⟩,⟨4102,3075,4646,40,7488810,59134059051155⟩]) (by decide +kernel)

theorem gate4at39 : GridCertificate 132140 39 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4168,2991,4628,45,6370312,49809994775711⟩,⟨3994,2994,4527,40,7340363,52119686098144⟩,⟨3994,2994,4543,38,7667115,54901144548535⟩]) (by decide +kernel)

theorem gate4at40 : GridCertificate 132140 40 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4060,2914,4520,43,6555080,45944547046088⟩,⟨3890,2916,4419,38,7588056,48217741117830⟩,⟨3890,2916,4434,36,7845420,50896916618957⟩]) (by decide +kernel)

theorem gate4at41 : GridCertificate 132140 41 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3910,2841,4346,40,6772494,41749624956279⟩,⟨3792,2843,4318,36,7878234,44936277241541⟩,⟨3792,2843,4332,34,8023725,47543678093692⟩]) (by decide +kernel)

theorem gate4at42 : GridCertificate 132140 42 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3861,2771,4316,39,6982783,39580713431010⟩,⟨3699,2773,4216,34,8179152,41947835451873⟩,⟨3699,2773,2753,0,8202030,44402798827068⟩]) (by decide +kernel)

theorem gate4at43 : GridCertificate 132140 43 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3769,2705,4212,37,7195552,36826211166411⟩,⟨3611,2707,4114,32,8380335,39297503689934⟩]) (by decide +kernel)

theorem gate4at44 : GridCertificate 132140 44 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3636,2642,4074,35,7406699,33637714035722⟩,⟨3527,2644,4009,30,8558640,36865042918950⟩]) (by decide +kernel)

theorem gate4at45 : GridCertificate 132140 45 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3529,2582,3955,33,7647794,31135106879638⟩,⟨3446,2583,3949,29,8736945,34612633910855⟩]) (by decide +kernel)

theorem gate4at46 : GridCertificate 132140 46 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3493,2524,3922,32,7862400,29695920153557⟩,⟨3370,2526,3841,27,8915250,32611466002203⟩]) (by decide +kernel)

theorem gate4at47 : GridCertificate 132140 47 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3375,2469,3789,30,8120800,27349595589700⟩,⟨3295,2470,3732,28,8746134,27940276618121⟩,⟨3295,2470,3784,27,9093555,29815492701773⟩]) (by decide +kernel)

theorem gate4at48 : GridCertificate 132140 48 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3224,2418,3619,28,8322498,24645645574685⟩,⟨3224,2418,3664,27,8970720,26202687096012⟩,⟨3224,2418,3665,25,9271860,27999999017459⟩]) (by decide +kernel)

theorem gate4at49 : GridCertificate 132140 49 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3158,2367,3559,27,8562858,23207130151093⟩,⟨3158,2367,3604,26,9244869,24714764418274⟩,⟨3158,2367,3603,24,9450165,26442408158069⟩]) (by decide +kernel)

theorem gate4at50 : GridCertificate 132140 50 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3092,2318,3504,26,8857217,21960688081989⟩,⟨3092,2318,3499,24,9626231,23419513226913⟩,⟨3092,2318,2305,0,9628470,25118098000547⟩]) (by decide +kernel)

theorem gate4at51 : GridCertificate 132140 51 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3031,2272,3433,25,9030604,20597735586753⟩,⟨3031,2272,3426,23,9806775,21997694674643⟩]) (by decide +kernel)

theorem gate4at52 : GridCertificate 132140 52 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2971,2227,3369,24,9267798,19426819510607⟩,⟨2971,2227,3361,22,9985080,20795573052801⟩]) (by decide +kernel)

theorem gate4at53 : GridCertificate 132140 53 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2914,2184,3309,23,9541761,18410037366283⟩,⟨2914,2184,3299,21,10163385,19743762835483⟩]) (by decide +kernel)

theorem gate4at54 : GridCertificate 132140 54 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2858,2142,3239,22,9751662,17329578614949⟩,⟨2858,2142,3283,21,10341690,18638460355716⟩]) (by decide +kernel)

theorem gate4at55 : GridCertificate 132140 55 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2806,2103,3177,21,10028659,16465211522014⟩,⟨2806,2103,3222,20,10519995,17769695764094⟩]) (by decide +kernel)

theorem gate4at56 : GridCertificate 132140 56 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2754,2064,3110,20,10288173,15584466909925⟩,⟨2754,2064,3155,19,10698300,16869765524170⟩]) (by decide +kernel)

theorem gate4at57 : GridCertificate 132140 57 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2895,2025,3223,23,8950833,14462992975875⟩,⟨2704,2027,3098,19,10876605,15458067703321⟩]) (by decide +kernel)

theorem gate4at58 : GridCertificate 132140 58 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2656,1991,3037,19,10823669,14114195698692⟩,⟨2656,1991,3019,17,11054910,15295108294617⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid2

section PartP16FenceGrid3
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate4at59 : GridCertificate 132140 59 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2611,1957,2971,18,11121039,13444024414272⟩,⟨2611,1957,3015,17,11233215,14636718525837⟩]) (by decide +kernel)

theorem gate4at60 : GridCertificate 132140 60 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2746,1921,3077,21,9507640,12321182993682⟩,⟨2566,1923,2954,17,11411520,13356315675291⟩]) (by decide +kernel)

theorem gate4at61 : GridCertificate 132140 61 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2523,1891,2888,17,11585958,12145741162303⟩,⟨2523,1891,1886,0,11589825,13203478611220⟩]) (by decide +kernel)

theorem gate4at62 : GridCertificate 132140 62 4 8340000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2591,1859,2897,19,9893254,10701538885730⟩,⟨2482,1860,2811,15,11768130,12162641103603⟩]) (by decide +kernel)

theorem gate5at21 : GridCertificate 132140 21 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨5352,3210,5533,98,2825742,50645493068405⟩,⟨5160,3234,5375,92,3006182,50028407672500⟩,⟨4767,3097,5005,80,3315603,42018876091861⟩,⟨4660,3261,5015,75,3781565,49604581061724⟩,⟨4371,3277,4809,64,4501110,50795111314835⟩,⟨4371,3277,4827,62,4635930,52553192077343⟩]) (by decide +kernel)

theorem gate5at22 : GridCertificate 132140 22 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4805,2992,4994,82,3128484,38093824906711⟩,⟨4693,3091,4947,76,3494003,42250478780042⟩,⟨4436,3104,4773,67,4048511,42798333517776⟩,⟨4159,3119,4601,57,4814235,44564880604166⟩]) (by decide +kernel)

theorem gate5at23 : GridCertificate 132140 23 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4125,2642,4314,68,3329092,22957629301697⟩,⟨4391,2954,4693,69,3787492,35975841806159⟩,⟨4232,2962,4606,60,4501199,38372689915378⟩,⟨3967,2975,4390,53,4992540,37736389666481⟩]) (by decide +kernel)

theorem gate5at24 : GridCertificate 132140 24 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4337,2818,4558,69,3518472,30148701668565⟩,⟨4147,2827,4430,61,4063800,31000252286222⟩,⟨3792,2843,4175,51,4943476,30990769509045⟩,⟨3792,2843,4216,50,5170845,32235362952406⟩]) (by decide +kernel)

theorem gate5at25 : GridCertificate 132140 25 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨4156,2700,4396,64,3729939,26495123677764⟩,⟨3876,2712,4194,55,4410152,26659218197124⟩,⟨3632,2723,4053,46,5349150,28312234659283⟩]) (by decide +kernel)

theorem gate5at26 : GridCertificate 132140 26 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3887,2595,4130,58,3921636,22343858953038⟩,⟨3719,2602,4032,50,4706903,23708979641895⟩,⟨3484,2612,3848,44,5343900,23471282432503⟩,⟨3484,2612,3889,43,5527455,24530119913380⟩]) (by decide +kernel)

theorem gate5at27 : GridCertificate 132140 27 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3737,2495,3990,54,4129457,19828439773981⟩,⟨3575,2501,3900,46,5035901,21304189891543⟩,⟨3349,2511,3724,40,5705760,21341614936365⟩]) (by decide +kernel)

theorem gate5at28 : GridCertificate 132140 28 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3583,2392,3834,50,4321974,17322212352135⟩,⟨3298,2413,3625,41,5354264,17901622426516⟩,⟨3223,2416,3618,37,5884065,19359817015510⟩]) (by decide +kernel)

theorem gate5at29 : GridCertificate 132140 29 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3401,2318,3650,46,4516316,15226265746203⟩,⟨3107,2329,3429,37,5681490,15595331151710⟩,⟨3107,2329,3466,36,6047716,16366327457255⟩,⟨3107,2329,2311,0,6062370,17156230847172⟩]) (by decide +kernel)

theorem gate5at30 : GridCertificate 132140 30 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3282,2237,3536,43,4736614,13685352600551⟩,⟨3202,2240,3499,39,5373276,14432005662081⟩,⟨2998,2247,3354,34,6240675,14552118226093⟩]) (by decide +kernel)

theorem gate5at31 : GridCertificate 132140 31 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3095,2165,3343,39,4984401,11926995879435⟩,⟨3095,2165,3393,36,5707857,13186864752059⟩,⟨2897,2172,3252,31,6418980,13438528221245⟩]) (by decide +kernel)

theorem gate5at32 : GridCertificate 132140 32 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2993,2094,3245,37,5151865,10705083993558⟩,⟨2887,2098,3185,33,5933235,11229084196295⟩,⟨2803,2101,3158,29,6597285,12222668484053⟩]) (by decide +kernel)

theorem gate5at33 : GridCertificate 132140 33 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2899,2028,3158,35,5367585,9722232962384⟩,⟨2714,2034,3006,30,6227103,9774602506413⟩,⟨2714,2034,3039,29,6678010,10317407448649⟩,⟨2714,2034,3039,27,6775590,10938740289989⟩]) (by decide +kernel)

theorem gate5at34 : GridCertificate 132140 34 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2810,1966,3073,33,5600896,8870784217019⟩,⟨2631,1972,2928,28,6585436,9018652594695⟩,⟨2631,1972,2962,27,6953895,9554716956915⟩]) (by decide +kernel)

theorem gate5at35 : GridCertificate 132140 35 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2728,1908,2985,31,5816840,8103164458650⟩,⟨2552,1913,2835,26,6871331,8246986410051⟩,⟨2552,1913,2870,25,7132200,8774974310111⟩]) (by decide +kernel)

theorem gate5at36 : GridCertificate 132140 36 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2649,1853,2896,29,6043813,7416470731567⟩,⟨2479,1858,2787,25,7195396,7630160199612⟩,⟨2479,1858,2781,23,7310505,8127768018199⟩]) (by decide +kernel)

theorem gate5at37 : GridCertificate 132140 37 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2575,1801,2810,27,6302221,6829410366422⟩,⟨2408,1805,2704,23,7488810,7089651822119⟩]) (by decide +kernel)

theorem gate5at38 : GridCertificate 132140 38 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2505,1752,2753,26,6513365,6281911951053⟩,⟨2343,1756,2649,22,7667115,6556817334867⟩]) (by decide +kernel)

theorem gate5at39 : GridCertificate 132140 39 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2468,1704,2681,27,5921865,5355471771812⟩,⟨2438,1705,2692,24,7003933,5957045721153⟩,⟨2280,1709,2566,22,7572136,5694097595948⟩,⟨2280,1709,2554,20,7845420,6087209951795⟩]) (by decide +kernel)

theorem gate5at40 : GridCertificate 132140 40 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2435,1659,2646,26,6088349,5026311022670⟩,⟨2302,1663,2548,22,7290610,5263041640039⟩,⟨2222,1665,2477,20,7953567,5312808288465⟩,⟨2222,1665,2511,19,8023725,5730726597668⟩]) (by decide +kernel)

theorem gate5at41 : GridCertificate 132140 41 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2315,1619,2514,24,6277858,4462986722830⟩,⟨2166,1623,2398,20,7573924,4623228058204⟩,⟨2166,1623,2426,19,8202030,4961123005122⟩]) (by decide +kernel)

theorem gate5at42 : GridCertificate 132140 42 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2258,1579,2460,23,6465849,4133266571343⟩,⟨2112,1583,2342,19,7832233,4292981041602⟩,⟨2112,1583,2370,18,8380335,4620483761047⟩]) (by decide +kernel)

theorem gate5at43 : GridCertificate 132140 43 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2203,1541,2406,22,6659560,3834685602541⟩,⟨2062,1545,2290,18,8133639,4013072677271⟩,⟨2062,1545,2318,17,8558640,4333918197343⟩]) (by decide +kernel)

theorem gate5at44 : GridCertificate 132140 44 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2152,1505,2351,21,6838381,3561094171372⟩,⟨2012,1508,2234,17,8427001,3740402455731⟩,⟨2012,1508,2263,16,8736945,4058912711749⟩]) (by decide +kernel)

theorem gate5at45 : GridCertificate 132140 45 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2103,1471,2297,20,7032205,3318262114027⟩,⟨1967,1474,2181,16,8753456,3514715541320⟩,⟨1967,1474,2210,15,8915250,3830055931405⟩]) (by decide +kernel)

theorem gate5at46 : GridCertificate 132140 46 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2056,1438,2244,19,7243760,3098588518319⟩,⟨1923,1441,2175,16,9030991,3311546418835⟩,⟨1923,1441,2151,14,9093555,3597562251429⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid3

section PartP16FenceEdge0
set_option linter.all false
set_option Elab.async false
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 4800000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact Tests Raw Layers
theorem edge3 : Boundary Foot 3 15 64 :=
  Boundary.push (P:=Foot) (i:=15) (u:=3) (Summit.grid gate3at15) <|
  Boundary.push (P:=Foot) (i:=16) (u:=3) (Summit.grid gate3at16) <|
  Boundary.push (P:=Foot) (i:=17) (u:=3) (Summit.grid gate3at17) <|
  Boundary.push (P:=Foot) (i:=18) (u:=3) (Summit.grid gate3at18) <|
  Boundary.push (P:=Foot) (i:=19) (u:=3) (Summit.grid gate3at19) <|
  Boundary.push (P:=Foot) (i:=20) (u:=3) (Summit.grid gate3at20) <|
  Boundary.push (P:=Foot) (i:=21) (u:=3) (Summit.grid gate3at21) <|
  Boundary.push (P:=Foot) (i:=22) (u:=3) (Summit.grid gate3at22) <|
  Boundary.push (P:=Foot) (i:=23) (u:=3) (Summit.grid gate3at23) <|
  Boundary.push (P:=Foot) (i:=24) (u:=3) (Summit.grid gate3at24) <|
  Boundary.push (P:=Foot) (i:=25) (u:=3) (Summit.grid gate3at25) <|
  Boundary.push (P:=Foot) (i:=26) (u:=3) (Summit.grid gate3at26) <|
  Boundary.push (P:=Foot) (i:=27) (u:=3) (Summit.grid gate3at27) <|
  Boundary.push (P:=Foot) (i:=28) (u:=3) (Summit.grid gate3at28) <|
  Boundary.push (P:=Foot) (i:=29) (u:=3) (Summit.grid gate3at29) <|
  Boundary.push (P:=Foot) (i:=30) (u:=3) (Summit.grid gate3at30) <|
  Boundary.push (P:=Foot) (i:=31) (u:=3) (Summit.grid gate3at31) <|
  Boundary.push (P:=Foot) (i:=32) (u:=3) (Summit.grid gate3at32) <|
  Boundary.push (P:=Foot) (i:=33) (u:=3) (Summit.grid gate3at33) <|
  Boundary.push (P:=Foot) (i:=34) (u:=3) (Summit.grid gate3at34) <|
  Boundary.push (P:=Foot) (i:=35) (u:=3) (Summit.grid gate3at35) <|
  Boundary.push (P:=Foot) (i:=36) (u:=3) (Summit.grid gate3at36) <|
  Boundary.push (P:=Foot) (i:=37) (u:=3) (Summit.grid gate3at37) <|
  Boundary.push (P:=Foot) (i:=38) (u:=3) (Summit.grid gate3at38) <|
  Boundary.push (P:=Foot) (i:=39) (u:=3) (Summit.grid gate3at39) <|
  Boundary.push (P:=Foot) (i:=40) (u:=3) (Summit.grid gate3at40) <|
  Boundary.push (P:=Foot) (i:=41) (u:=3) (Summit.grid gate3at41) <|
  Boundary.push (P:=Foot) (i:=42) (u:=3) (Summit.grid gate3at42) <|
  Boundary.push (P:=Foot) (i:=43) (u:=3) (Summit.grid gate3at43) <|
  Boundary.push (P:=Foot) (i:=44) (u:=3) (Summit.grid gate3at44) <|
  Boundary.push (P:=Foot) (i:=45) (u:=3) (Summit.grid gate3at45) <|
  Boundary.push (P:=Foot) (i:=46) (u:=3) (Summit.grid gate3at46) <|
  Boundary.push (P:=Foot) (i:=47) (u:=3) (Summit.grid gate3at47) <|
  Boundary.push (P:=Foot) (i:=48) (u:=3) (Summit.grid gate3at48) <|
  Boundary.push (P:=Foot) (i:=49) (u:=3) (Summit.grid gate3at49) <|
  Boundary.push (P:=Foot) (i:=50) (u:=3) (Summit.grid gate3at50) <|
  Boundary.push (P:=Foot) (i:=51) (u:=3) (Summit.grid gate3at51) <|
  Boundary.push (P:=Foot) (i:=52) (u:=3) (Summit.grid gate3at52) <|
  Boundary.push (P:=Foot) (i:=53) (u:=3) (Summit.grid gate3at53) <|
  Boundary.push (P:=Foot) (i:=54) (u:=3) (Summit.grid gate3at54) <|
  Boundary.push (P:=Foot) (i:=55) (u:=3) (Summit.grid gate3at55) <|
  Boundary.push (P:=Foot) (i:=56) (u:=3) (Summit.grid gate3at56) <|
  Boundary.push (P:=Foot) (i:=57) (u:=3) (Summit.grid gate3at57) <|
  Boundary.push (P:=Foot) (i:=58) (u:=3) (Summit.grid gate3at58) <|
  Boundary.push (P:=Foot) (i:=59) (u:=3) (Summit.grid gate3at59) <|
  Boundary.push (P:=Foot) (i:=60) (u:=3) (Summit.grid gate3at60) <|
  Boundary.push (P:=Foot) (i:=61) (u:=3) (Summit.grid gate3at61) <|
  Boundary.push (P:=Foot) (i:=62) (u:=3) (Summit.grid gate3at62) <|
  Boundary.push (P:=Foot) (i:=63) (u:=3) (Summit.grid gate3at63) <|
  Boundary.stop
theorem edge4 : Boundary Foot 4 18 63 :=
  Boundary.push (P:=Foot) (i:=18) (u:=4) (Summit.grid gate4at18) <|
  Boundary.push (P:=Foot) (i:=19) (u:=4) (Summit.grid gate4at19) <|
  Boundary.push (P:=Foot) (i:=20) (u:=4) (Summit.grid gate4at20) <|
  Boundary.push (P:=Foot) (i:=21) (u:=4) (Summit.grid gate4at21) <|
  Boundary.push (P:=Foot) (i:=22) (u:=4) (Summit.grid gate4at22) <|
  Boundary.push (P:=Foot) (i:=23) (u:=4) (Summit.grid gate4at23) <|
  Boundary.push (P:=Foot) (i:=24) (u:=4) (Summit.grid gate4at24) <|
  Boundary.push (P:=Foot) (i:=25) (u:=4) (Summit.grid gate4at25) <|
  Boundary.push (P:=Foot) (i:=26) (u:=4) (Summit.grid gate4at26) <|
  Boundary.push (P:=Foot) (i:=27) (u:=4) (Summit.grid gate4at27) <|
  Boundary.push (P:=Foot) (i:=28) (u:=4) (Summit.grid gate4at28) <|
  Boundary.push (P:=Foot) (i:=29) (u:=4) (Summit.grid gate4at29) <|
  Boundary.push (P:=Foot) (i:=30) (u:=4) (Summit.grid gate4at30) <|
  Boundary.push (P:=Foot) (i:=31) (u:=4) (Summit.grid gate4at31) <|
  Boundary.push (P:=Foot) (i:=32) (u:=4) (Summit.grid gate4at32) <|
  Boundary.push (P:=Foot) (i:=33) (u:=4) (Summit.grid gate4at33) <|
  Boundary.push (P:=Foot) (i:=34) (u:=4) (Summit.grid gate4at34) <|
  Boundary.push (P:=Foot) (i:=35) (u:=4) (Summit.grid gate4at35) <|
  Boundary.push (P:=Foot) (i:=36) (u:=4) (Summit.grid gate4at36) <|
  Boundary.push (P:=Foot) (i:=37) (u:=4) (Summit.grid gate4at37) <|
  Boundary.push (P:=Foot) (i:=38) (u:=4) (Summit.grid gate4at38) <|
  Boundary.push (P:=Foot) (i:=39) (u:=4) (Summit.grid gate4at39) <|
  Boundary.push (P:=Foot) (i:=40) (u:=4) (Summit.grid gate4at40) <|
  Boundary.push (P:=Foot) (i:=41) (u:=4) (Summit.grid gate4at41) <|
  Boundary.push (P:=Foot) (i:=42) (u:=4) (Summit.grid gate4at42) <|
  Boundary.push (P:=Foot) (i:=43) (u:=4) (Summit.grid gate4at43) <|
  Boundary.push (P:=Foot) (i:=44) (u:=4) (Summit.grid gate4at44) <|
  Boundary.push (P:=Foot) (i:=45) (u:=4) (Summit.grid gate4at45) <|
  Boundary.push (P:=Foot) (i:=46) (u:=4) (Summit.grid gate4at46) <|
  Boundary.push (P:=Foot) (i:=47) (u:=4) (Summit.grid gate4at47) <|
  Boundary.push (P:=Foot) (i:=48) (u:=4) (Summit.grid gate4at48) <|
  Boundary.push (P:=Foot) (i:=49) (u:=4) (Summit.grid gate4at49) <|
  Boundary.push (P:=Foot) (i:=50) (u:=4) (Summit.grid gate4at50) <|
  Boundary.push (P:=Foot) (i:=51) (u:=4) (Summit.grid gate4at51) <|
  Boundary.push (P:=Foot) (i:=52) (u:=4) (Summit.grid gate4at52) <|
  Boundary.push (P:=Foot) (i:=53) (u:=4) (Summit.grid gate4at53) <|
  Boundary.push (P:=Foot) (i:=54) (u:=4) (Summit.grid gate4at54) <|
  Boundary.push (P:=Foot) (i:=55) (u:=4) (Summit.grid gate4at55) <|
  Boundary.push (P:=Foot) (i:=56) (u:=4) (Summit.grid gate4at56) <|
  Boundary.push (P:=Foot) (i:=57) (u:=4) (Summit.grid gate4at57) <|
  Boundary.push (P:=Foot) (i:=58) (u:=4) (Summit.grid gate4at58) <|
  Boundary.push (P:=Foot) (i:=59) (u:=4) (Summit.grid gate4at59) <|
  Boundary.push (P:=Foot) (i:=60) (u:=4) (Summit.grid gate4at60) <|
  Boundary.push (P:=Foot) (i:=61) (u:=4) (Summit.grid gate4at61) <|
  Boundary.push (P:=Foot) (i:=62) (u:=4) (Summit.grid gate4at62) <|
  Boundary.stop
end Pine71.Credits
end PartP16FenceEdge0

section PartP16FenceGrid4
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate5at47 : GridCertificate 132140 47 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2010,1406,2189,18,7452017,2890484104912⟩,⟨1880,1409,2122,15,9271860,3118542813333⟩]) (by decide +kernel)

theorem gate5at48 : GridCertificate 132140 48 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1792,1252,1963,16,7633547,1850381041335⟩,⟨1840,1379,2056,14,9450165,2904733819011⟩]) (by decide +kernel)

theorem gate5at49 : GridCertificate 132140 49 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1926,1347,2122,17,7840417,2541213070872⟩,⟨1802,1350,2053,14,9628470,2754281701402⟩]) (by decide +kernel)

theorem gate5at50 : GridCertificate 132140 50 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1886,1319,2062,16,8009105,2368206275790⟩,⟨1764,1322,1996,13,9806775,2601089341725⟩]) (by decide +kernel)

theorem gate5at51 : GridCertificate 132140 51 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1683,1176,1843,14,8253909,1526618504678⟩,⟨1728,1295,1938,12,9985080,2463148016683⟩]) (by decide +kernel)

theorem gate5at52 : GridCertificate 132140 52 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1812,1267,1996,15,8414921,2099416133218⟩,⟨1694,1269,1927,12,10163385,2315792228876⟩]) (by decide +kernel)

theorem gate5at53 : GridCertificate 132140 53 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1776,1242,1939,14,8657225,1973512025727⟩,⟨1662,1245,1870,11,10341690,2210749288909⟩]) (by decide +kernel)

theorem gate5at54 : GridCertificate 132140 54 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1743,1219,1929,14,8819819,1867074618923⟩,⟨1630,1221,1860,11,10519995,2083913722661⟩]) (by decide +kernel)

theorem gate5at55 : GridCertificate 132140 55 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1710,1196,1869,13,9044594,1754367236608⟩,⟨1599,1198,1799,10,10698300,1986750438693⟩]) (by decide +kernel)

theorem gate5at56 : GridCertificate 132140 56 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1679,1174,1863,13,9254702,1668311280261⟩,⟨1570,1176,1744,11,10371516,1629366699098⟩,⟨1570,1176,1761,10,10876605,1805035348821⟩]) (by decide +kernel)

theorem gate5at57 : GridCertificate 132140 57 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1649,1153,1801,12,9477748,1569953681338⟩,⟨1578,1154,1764,11,10623690,1604807002133⟩,⟨1542,1155,1755,10,11054910,1715656684992⟩]) (by decide +kernel)

theorem gate5at58 : GridCertificate 132140 58 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1619,1132,1794,12,9678948,1490806360644⟩,⟨1514,1134,1675,10,10949298,1465357383327⟩,⟨1514,1134,1692,9,11233215,1638804797913⟩]) (by decide +kernel)

theorem gate5at59 : GridCertificate 132140 59 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1552,1113,1702,11,9874138,1350403443719⟩,⟨1488,1115,1667,10,11114595,1392494929119⟩,⟨1488,1115,1681,9,11411520,1549683364016⟩]) (by decide +kernel)

theorem gate5at60 : GridCertificate 132140 60 5 10425000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1565,1094,1726,11,10134031,1343813597815⟩,⟨1508,1095,1697,10,11430499,1396131758566⟩,⟨1462,1096,1679,9,11589825,1483814638859⟩]) (by decide +kernel)

theorem gate6at24 : GridCertificate 132140 24 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3142,1912,3239,48,3403622,7360057944459⟩,⟨3039,1918,3137,44,3646469,7267768335579⟩,⟨3004,1951,3162,43,3972760,7821403220593⟩,⟨2808,1964,2993,38,4423925,7557226049824⟩,⟨2808,1964,3033,35,5067925,8309244777848⟩,⟨2635,1975,2906,33,5349150,7868210972068⟩]) (by decide +kernel)

theorem gate6at25 : GridCertificate 132140 25 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨3053,1858,3133,45,3480645,6657443874953⟩,⟨2837,1843,2978,40,3998946,6256788651663⟩,⟨2754,1877,2934,37,4449687,6639214955294⟩,⟨2689,1881,2922,34,5084418,7023510027001⟩,⟨2523,1891,2768,31,5410883,6636689904722⟩,⟨2523,1891,2796,30,5527455,6974924921082⟩]) (by decide +kernel)

theorem gate6at26 : GridCertificate 132140 26 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2725,1707,2810,39,3670967,4655159596483⟩,⟨2637,1713,2762,37,3986948,4664341561958⟩,⟨2694,1798,2862,36,4429852,5792611967566⟩,⟨2579,1804,2778,32,5045739,5907083633958⟩,⟨2420,1814,2679,28,5705760,6025108916263⟩]) (by decide +kernel)

theorem gate6at27 : GridCertificate 132140 27 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2654,1724,2778,36,4127701,4903044869040⟩,⟨2539,1730,2707,33,4624918,4933238005138⟩,⟨2479,1734,2694,30,5336666,5258061503636⟩,⟨2325,1743,2545,27,5716696,4988576292175⟩,⟨2325,1743,2572,26,5884065,5270910447443⟩]) (by decide +kernel)

theorem gate6at28 : GridCertificate 132140 28 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2491,1663,2627,33,4353058,4195455674974⟩,⟨2385,1668,2564,30,4931395,4262913351594⟩,⟨2238,1677,2455,26,5749667,4304770797364⟩,⟨2238,1677,2479,25,6062370,4544015127958⟩]) (by decide +kernel)

theorem gate6at29 : GridCertificate 132140 29 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2431,1601,2567,31,4563495,3813848212837⟩,⟨2299,1608,2459,27,5236861,3834114017976⟩,⟨2155,1615,2391,24,6238377,3937166594223⟩,⟨2155,1615,1607,0,6240675,4157278769704⟩]) (by decide +kernel)

theorem gate6at30 : GridCertificate 132140 30 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2317,1547,2467,29,4794155,3362252091732⟩,⟨2219,1552,2385,25,5574135,3480797685135⟩,⟨2080,1559,2321,22,6418980,3612582882310⟩]) (by decide +kernel)

theorem gate6at31 : GridCertificate 132140 31 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2238,1494,2390,27,5046182,3032639591165⟩,⟨2143,1499,2342,24,5915839,3172635575055⟩,⟨2010,1506,2198,21,6405121,3029935089965⟩,⟨2010,1506,2223,20,6597285,3237090737977⟩]) (by decide +kernel)

theorem gate6at32 : GridCertificate 132140 32 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2193,1444,2314,27,4726627,2593523087699⟩,⟨2073,1450,2233,24,5439182,2615527725798⟩,⟨1943,1456,2127,20,6532843,2687166859706⟩,⟨1943,1456,2150,19,6775590,2872821954701⟩]) (by decide +kernel)

theorem gate6at33 : GridCertificate 132140 33 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2098,1400,2215,25,4913601,2299105725306⟩,⟨2008,1404,2156,22,5727076,2383175642432⟩,⟨1882,1410,2091,19,6953895,2491087603661⟩]) (by decide +kernel)

theorem gate6at34 : GridCertificate 132140 34 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨2059,1356,2180,24,5085754,2122144604470⟩,⟨1946,1361,2104,21,5956271,2167029335295⟩,⟨1823,1366,2040,18,7132200,2273922988586⟩]) (by decide +kernel)

theorem gate6at35 : GridCertificate 132140 35 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1948,1317,2065,22,5292998,1854506564086⟩,⟨1888,1320,2061,20,6265857,1994865246481⟩,⟨1768,1325,1958,16,7310505,2105034975454⟩]) (by decide +kernel)

theorem gate6at36 : GridCertificate 132140 36 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1915,1278,2029,21,5462635,1719226127270⟩,⟨1833,1282,1976,18,6560695,1825745475112⟩,⟨1778,1284,1954,17,7177785,1861123782134⟩,⟨1717,1287,1931,16,7488810,1900830966036⟩]) (by decide +kernel)

theorem gate6at37 : GridCertificate 132140 37 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1862,1242,1979,20,5650288,1572833523148⟩,⟨1782,1246,1927,17,6844817,1681389976652⟩,⟨1668,1250,1823,15,7555456,1625168672555⟩,⟨1668,1250,1844,14,7667115,1766019228453⟩]) (by decide +kernel)

theorem gate6at38 : GridCertificate 132140 38 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1788,1209,1914,19,5855371,1416829671351⟩,⟨1732,1211,1879,16,7168881,1552322769812⟩,⟨1623,1216,1818,15,7845420,1513828212734⟩]) (by decide +kernel)

theorem gate6at39 : GridCertificate 132140 39 6 12510000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1728,1177,1855,18,6043062,1286015222175⟩,⟨1686,1179,1827,15,7452097,1433294190258⟩,⟨1579,1183,1768,14,8023725,1401075756091⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid4

section PartP16FenceGrid6
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate7at37 : GridCertificate 132140 37 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1451,942,1528,15,5711383,561631030730⟩,⟨1355,947,1478,13,6984229,580870466291⟩,⟨1271,952,1384,11,7814750,565626649297⟩,⟨1271,952,955,0,7845420,620783781604⟩]) (by decide +kernel)

theorem gate7at38 : GridCertificate 132140 38 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1411,916,1482,14,5937888,514416233391⟩,⟨1318,921,1437,12,7405723,540454660264⟩,⟨1235,925,1343,10,8023725,529368300989⟩]) (by decide +kernel)

theorem gate7at39 : GridCertificate 132140 39 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1339,894,1412,13,6173184,456154163338⟩,⟨1282,896,1394,11,7862255,503235475539⟩,⟨1202,900,1346,10,8202030,499122293069⟩]) (by decide +kernel)

theorem gate7at40 : GridCertificate 132140 40 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1339,869,1420,13,6282884,434360260524⟩,⟨1170,877,1278,10,7983971,414425545907⟩,⟨1170,877,1284,9,8380335,454744409552⟩]) (by decide +kernel)

theorem gate7at41 : GridCertificate 132140 41 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1304,847,1374,12,6547466,400961874485⟩,⟨1217,851,1335,10,8469375,432433924333⟩,⟨1140,854,1241,8,8558640,430811870109⟩]) (by decide +kernel)

theorem gate7at42 : GridCertificate 132140 42 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1216,828,1289,11,6813573,346738219754⟩,⟨1112,833,1239,9,8736945,369761155819⟩]) (by decide +kernel)

theorem gate7at43 : GridCertificate 132140 43 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1241,806,1314,11,6945776,342534214707⟩,⟨1158,809,1277,9,8915250,374179683521⟩]) (by decide +kernel)

theorem gate7at44 : GridCertificate 132140 44 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1158,789,1229,10,7216185,296799222649⟩,⟨1059,793,1183,8,9093555,322590794287⟩]) (by decide +kernel)

theorem gate7at45 : GridCertificate 132140 45 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1184,768,1257,10,7406817,295550017193⟩,⟨1105,772,1225,8,9271860,332099915876⟩]) (by decide +kernel)

theorem gate7at46 : GridCertificate 132140 46 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1079,754,1153,9,7665800,247469111023⟩,⟨1011,757,1131,7,9450165,287607699468⟩]) (by decide +kernel)

theorem gate7at47 : GridCertificate 132140 47 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1089,736,1166,9,7797997,241011421248⟩,⟨988,740,1116,7,9628470,263992269277⟩]) (by decide +kernel)

theorem gate7at48 : GridCertificate 132140 48 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1032,721,1090,8,8042663,212621494195⟩,⟨1032,721,1134,8,9055834,234591012055⟩,⟨1032,721,1134,7,9806775,259958073121⟩]) (by decide +kernel)

theorem gate7at49 : GridCertificate 132140 49 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1010,706,1087,8,8306311,201376612578⟩,⟨1010,706,1083,7,9604270,221003191136⟩,⟨946,708,1040,6,9985080,225905464497⟩]) (by decide +kernel)

theorem gate7at50 : GridCertificate 132140 50 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1034,690,1108,8,8430430,200546161390⟩,⟨989,691,1072,7,9669630,205068954413⟩,⟨926,693,1027,6,10163385,208308071244⟩]) (by decide +kernel)

theorem gate7at51 : GridCertificate 132140 51 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨969,677,1030,7,8902520,177209887863⟩,⟨907,679,982,6,10341690,178067159586⟩]) (by decide +kernel)

theorem gate7at52 : GridCertificate 132140 52 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨949,663,1021,7,9000999,165346805247⟩,⟨890,666,972,6,10382489,166060422775⟩,⟨890,666,968,5,10519995,188957136340⟩]) (by decide +kernel)

theorem gate7at53 : GridCertificate 132140 53 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨966,649,1038,7,9159896,164157918950⟩,⟨930,650,1008,6,10698300,172208036698⟩]) (by decide +kernel)

theorem gate7at54 : GridCertificate 132140 54 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨872,609,932,6,9573661,121821615592⟩,⟨913,638,1010,6,10876605,165779937868⟩]) (by decide +kernel)

theorem gate7at55 : GridCertificate 132140 55 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨896,626,957,6,9844658,138861865158⟩,⟨839,628,910,5,11054910,141681729790⟩]) (by decide +kernel)

theorem gate7at56 : GridCertificate 132140 56 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨879,614,949,6,9920179,130133134135⟩,⟨823,616,900,5,11233215,131826055944⟩]) (by decide +kernel)

theorem gate7at57 : GridCertificate 132140 57 7 14595000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨884,602,957,6,10063542,127055548444⟩,⟨863,603,934,5,11411520,137928956034⟩]) (by decide +kernel)

theorem gate8at29 : GridCertificate 132140 29 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1746,959,1762,21,3992217,679797428048⟩,⟨1640,968,1666,19,4342064,643391178665⟩,⟨1508,979,1569,17,4940532,610808080887⟩,⟨1412,987,1486,14,5998340,621859380666⟩,⟨1412,987,1530,14,6597285,667593505863⟩]) (by decide +kernel)

theorem gate8at30 : GridCertificate 132140 30 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1562,936,1585,18,4342825,547518346433⟩,⟨1456,945,1503,16,4942710,529744322704⟩,⟨1362,952,1448,14,5946829,537555693184⟩,⟨1362,952,1454,13,6575239,573373008851⟩,⟨1280,959,1405,12,6775590,564249692333⟩]) (by decide +kernel)

theorem gate8at31 : GridCertificate 132140 31 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1509,905,1534,17,4494582,487419264631⟩,⟨1405,913,1455,15,5175595,473835805708⟩,⟨1315,919,1405,13,6324184,486408866988⟩,⟨1315,919,1412,12,6953895,522415017806⟩]) (by decide +kernel)

theorem gate8at32 : GridCertificate 132140 32 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1460,875,1486,16,4668398,435954358080⟩,⟨1359,882,1412,14,5463139,427811622656⟩,⟨1272,889,1366,12,6785714,446408873190⟩,⟨1195,895,1318,11,7132200,439576377241⟩]) (by decide +kernel)

theorem gate8at33 : GridCertificate 132140 33 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1414,847,1450,15,4998256,399236466062⟩,⟨1316,854,1382,13,5958649,398010015161⟩,⟨1156,866,1251,10,7310505,385626860297⟩]) (by decide +kernel)

theorem gate8at34 : GridCertificate 132140 34 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1335,824,1372,14,5112358,343240716839⟩,⟨1276,828,1333,12,6200243,359815776156⟩,⟨1119,839,1247,10,7488810,355288723034⟩]) (by decide +kernel)

theorem gate8at35 : GridCertificate 132140 35 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1269,801,1309,13,5332349,301950276928⟩,⟨1156,808,1233,11,6552365,297900060882⟩,⟨1156,808,1234,10,7353912,320210881363⟩,⟨1086,813,1190,9,7667115,319258626741⟩]) (by decide +kernel)

theorem gate8at36 : GridCertificate 132140 36 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1200,779,1241,12,5539686,262878579638⟩,⟨1122,784,1192,10,6987391,274515573297⟩,⟨1054,789,1145,9,7845420,271275698462⟩]) (by decide +kernel)

theorem gate8at37 : GridCertificate 132140 37 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1213,754,1261,12,5708309,254752183393⟩,⟨1090,762,1177,10,7096786,249456577506⟩,⟨1090,762,1177,9,8023725,269624598921⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid6

section PartP16FenceGrid7
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate8at38 : GridCertificate 132140 38 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1134,736,1183,11,5919252,218893341398⟩,⟨1060,741,1135,9,7574109,231322382256⟩,⟨995,745,1090,8,8202030,230121811550⟩]) (by decide +kernel)

theorem gate8at39 : GridCertificate 132140 39 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1104,716,1142,10,6240906,201881460807⟩,⟨1032,721,1085,9,6906044,194562023360⟩,⟨1032,721,1122,9,7673832,211307269289⟩,⟨1032,721,1122,8,8380335,230603784057⟩]) (by decide +kernel)

theorem gate8at40 : GridCertificate 132140 40 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1090,697,1138,10,6339885,188543985913⟩,⟨1005,702,1085,8,8363109,199724222766⟩,⟨942,705,1042,7,8558640,200552439290⟩]) (by decide +kernel)

theorem gate8at41 : GridCertificate 132140 41 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1048,680,1084,9,6646159,170527869917⟩,⟨918,687,1000,7,8736945,170935645869⟩]) (by decide +kernel)

theorem gate8at42 : GridCertificate 132140 42 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1022,663,1073,9,6777873,157120192114⟩,⟨953,666,1029,7,8915250,171672979503⟩]) (by decide +kernel)

theorem gate8at43 : GridCertificate 132140 43 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨964,648,1005,8,7107728,138045963392⟩,⟨889,621,944,7,8041050,118053921944⟩,⟨930,650,1016,7,9093555,157314328391⟩]) (by decide +kernel)

theorem gate8at44 : GridCertificate 132140 44 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨973,631,1017,8,7245597,134033621193⟩,⟨851,637,938,6,9271860,137700474143⟩]) (by decide +kernel)

theorem gate8at45 : GridCertificate 132140 45 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨888,620,927,7,7568952,112682011230⟩,⟨888,620,976,6,9450165,143474601337⟩]) (by decide +kernel)

theorem gate8at46 : GridCertificate 132140 46 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨894,604,939,7,7795340,109728656721⟩,⟨866,606,912,6,9085486,115184598825⟩,⟨866,606,962,6,9628470,131303229648⟩]) (by decide +kernel)

theorem gate8at47 : GridCertificate 132140 47 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨908,589,953,7,7917575,107649554659⟩,⟨848,592,902,6,9133892,106228732577⟩,⟨794,594,859,5,9806775,108300021815⟩]) (by decide +kernel)

theorem gate8at48 : GridCertificate 132140 48 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨829,579,865,6,8356941,91043418485⟩,⟨829,579,905,6,9565272,101802601595⟩,⟨776,581,859,5,9985080,102784737367⟩]) (by decide +kernel)

theorem gate8at49 : GridCertificate 132140 49 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨811,567,856,6,8432763,84602048426⟩,⟨760,569,808,5,9846308,84400910784⟩,⟨811,567,894,5,10163385,107783380849⟩]) (by decide +kernel)

theorem gate8at50 : GridCertificate 132140 50 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨851,552,891,6,8725093,88058859327⟩,⟨795,555,844,5,10341690,89049958453⟩]) (by decide +kernel)

theorem gate8at51 : GridCertificate 132140 51 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨834,541,889,6,8980514,83684918473⟩,⟨778,543,839,5,10519995,83419410782⟩]) (by decide +kernel)

theorem gate8at52 : GridCertificate 132140 52 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨762,532,797,5,9438284,70108459973⟩,⟨762,532,842,5,10698300,80289588555⟩]) (by decide +kernel)

theorem gate8at53 : GridCertificate 132140 53 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨748,522,790,5,9499664,65690182475⟩,⟨700,524,743,4,10876605,66980511229⟩]) (by decide +kernel)

theorem gate8at54 : GridCertificate 132140 54 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨760,510,802,5,9669632,64717662361⟩,⟨686,513,737,4,11054910,62480121809⟩]) (by decide +kernel)

theorem gate8at55 : GridCertificate 132140 55 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨771,500,818,5,9982213,65031663329⟩,⟨674,504,736,4,11233215,59762963653⟩]) (by decide +kernel)

theorem gate8at56 : GridCertificate 132140 56 8 16680000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨756,490,815,5,10176433,61566274447⟩,⟨705,492,764,4,11411520,62200180644⟩]) (by decide +kernel)

theorem gate9at32 : GridCertificate 132140 32 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1313,721,1314,14,4384213,237751099529⟩,⟨1194,693,1201,12,4893782,192339105644⟩,⟨1136,737,1178,11,5795608,221779809246⟩,⟨1063,743,1121,10,6366943,212409650937⟩,⟨1063,743,1120,9,7206157,228603207050⟩,⟨1000,749,1080,8,7310505,230241938925⟩]) (by decide +kernel)

theorem gate9at33 : GridCertificate 132140 33 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1249,697,1249,13,4518085,204144185995⟩,⟨1020,610,1031,10,5165226,112041171358⟩,⟨1099,713,1144,10,6333104,204753662489⟩,⟨1029,719,1092,9,7091644,199316030667⟩,⟨967,724,1049,8,7488810,198296982798⟩]) (by decide +kernel)

theorem gate9at34 : GridCertificate 132140 34 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1174,682,1180,12,4739836,177940726065⟩,⟨1142,684,1163,11,5419631,182873282765⟩,⟨996,696,1054,9,6745510,169769618181⟩,⟨996,696,1052,8,7667115,183968566404⟩]) (by decide +kernel)

theorem gate9at35 : GridCertificate 132140 35 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1123,662,1142,11,5258451,162766002010⟩,⟨1059,668,1084,10,5671696,155222713113⟩,⟨987,640,1022,9,6191589,130849760253⟩,⟨966,675,1054,8,7845420,172179210445⟩]) (by decide +kernel)

theorem gate9at36 : GridCertificate 132140 36 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1061,645,1076,10,5467377,141227043008⟩,⟨988,640,1012,9,5945123,127810546736⟩,⟨938,655,1010,8,7617459,144895844879⟩,⟨880,659,966,7,8023725,143941911603⟩]) (by decide +kernel)

theorem gate9at37 : GridCertificate 132140 37 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨976,624,999,9,5826559,117094759330⟩,⟨973,631,1026,8,7441660,139238397653⟩,⟨910,636,979,7,8202030,138195254857⟩]) (by decide +kernel)

theorem gate9at38 : GridCertificate 132140 38 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨990,611,1012,9,5889514,115581450429⟩,⟨947,614,969,8,6491614,113651541380⟩,⟨885,618,967,7,8380335,125523237863⟩]) (by decide +kernel)

theorem gate9at39 : GridCertificate 132140 39 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨920,597,943,8,6290334,99779290425⟩,⟨860,601,930,7,8122005,107074195929⟩,⟨808,605,887,6,8558640,107427754991⟩]) (by decide +kernel)

theorem gate9at40 : GridCertificate 132140 40 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨920,580,946,8,6353641,94403151625⟩,⟨859,584,890,7,7076936,90237534304⟩,⟨896,581,950,7,8025087,105081784929⟩,⟨838,585,904,6,8736945,104964184713⟩]) (by decide +kernel)

theorem gate9at41 : GridCertificate 132140 41 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨830,553,856,7,6662443,72512019138⟩,⟨816,570,881,6,8915250,92814399119⟩]) (by decide +kernel)

theorem gate9at42 : GridCertificate 132140 42 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨851,552,877,7,6851791,76818195342⟩,⟨796,556,826,6,7799796,74874783046⟩,⟨796,556,863,6,8925680,83364987513⟩,⟨747,559,821,5,9093555,84631573173⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid7

section PartP16FenceGrid8
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate9at43 : GridCertificate 132140 43 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨852,537,882,7,6955544,73332366942⟩,⟨776,542,814,6,7823034,68163323826⟩,⟨830,539,888,6,9011618,83780885879⟩,⟨728,545,809,5,9271860,76955257612⟩]) (by decide +kernel)

theorem gate9at44 : GridCertificate 132140 44 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨780,527,803,6,7394667,61942047753⟩,⟨811,526,857,6,8446351,72597638934⟩,⟨758,529,811,5,9450165,72848992633⟩]) (by decide +kernel)

theorem gate9at45 : GridCertificate 132140 45 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨791,513,816,6,7581487,60743261351⟩,⟨739,516,767,5,8871641,59986719395⟩,⟨739,516,811,5,9628470,68757986664⟩]) (by decide +kernel)

theorem gate9at46 : GridCertificate 132140 46 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨773,501,806,6,7617395,55882172474⟩,⟨722,504,755,5,8825168,54670968121⟩,⟨722,504,796,5,9806775,62236578261⟩]) (by decide +kernel)

theorem gate9at47 : GridCertificate 132140 47 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨760,484,774,6,6862331,46761329874⟩,⟨706,493,755,5,9169412,51991653960⟩,⟨662,496,710,4,9985080,52934898093⟩]) (by decide +kernel)

theorem gate9at48 : GridCertificate 132140 48 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨707,481,732,5,8319890,45597960667⟩,⟨739,479,790,5,9667994,54665867032⟩,⟨647,485,713,4,10163385,50721417812⟩]) (by decide +kernel)

theorem gate9at49 : GridCertificate 132140 49 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨724,469,749,5,8550885,45651194167⟩,⟨634,474,671,4,10091037,41534684042⟩,⟨676,472,745,4,10341690,53391058784⟩]) (by decide +kernel)

theorem gate9at50 : GridCertificate 132140 50 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨708,459,745,5,8750416,42922694102⟩,⟨662,462,696,4,10497952,43019486930⟩,⟨620,464,478,0,10519995,45583604250⟩]) (by decide +kernel)

theorem gate9at51 : GridCertificate 132140 51 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨685,437,698,5,7558978,32654471577⟩,⟨601,389,617,4,8715836,21514185005⟩,⟨648,452,684,4,10339945,39188725993⟩,⟨607,454,641,3,10698300,41220232197⟩]) (by decide +kernel)

theorem gate9at52 : GridCertificate 132140 52 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨689,434,704,5,7676546,32868606510⟩,⟨635,443,688,4,10811902,37965889709⟩,⟨595,445,642,3,10876605,39480444030⟩]) (by decide +kernel)

theorem gate9at53 : GridCertificate 132140 53 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨622,434,650,4,9516800,31503014730⟩,⟨667,432,719,4,11054910,40125101240⟩]) (by decide +kernel)

theorem gate9at54 : GridCertificate 132140 54 9 18765000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨653,423,676,4,9852677,32807639682⟩,⟨571,427,601,3,11233215,30558968620⟩]) (by decide +kernel)

theorem gate10at35 : GridCertificate 132140 35 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨1059,557,1051,10,4806666,99784485423⟩,⟨980,564,991,9,5481182,94473142451⟩,⟨918,570,930,8,5955040,88918600621⟩,⟨829,579,854,7,6585222,81072358654⟩,⟨829,579,882,7,7349926,87696291067⟩,⟨779,583,838,6,8023725,86843532705⟩]) (by decide +kernel)

theorem gate10at36 : GridCertificate 132140 36 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨968,531,962,9,4963919,77052289154⟩,⟨920,551,923,8,5724308,81109906670⟩,⟨857,557,896,7,7228617,84077962453⟩,⟨803,561,850,6,8202030,83022026649⟩]) (by decide +kernel)

theorem gate10at37 : GridCertificate 132140 37 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨906,534,912,8,5665250,73550244897⟩,⟨833,540,878,7,7140192,74642942290⟩,⟨780,545,829,6,8186807,73094819351⟩,⟨734,549,790,5,8380335,74585755748⟩]) (by decide +kernel)

theorem gate10at38 : GridCertificate 132140 38 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨893,518,894,8,5404694,65527519177⟩,⟨841,523,859,7,6482471,66014230041⟩,⟨758,530,786,6,7277371,60242823854⟩,⟨758,530,817,6,8219615,66196088328⟩,⟨712,533,774,5,8558640,66225440311⟩]) (by decide +kernel)

theorem gate10at39 : GridCertificate 132140 39 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨900,502,903,8,5474762,62801318648⟩,⟨823,500,828,7,5927271,54591307653⟩,⟨788,511,817,6,7640461,61346750496⟩,⟨738,515,773,5,8736945,61558084551⟩]) (by decide +kernel)

theorem gate10at40 : GridCertificate 132140 40 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨803,480,807,7,5678730,46843671889⟩,⟨767,497,786,6,7086589,52385952476⟩,⟨767,497,815,6,7953725,57293165044⟩,⟨718,501,768,5,8915250,56837337974⟩]) (by decide +kernel)

theorem gate10at41 : GridCertificate 132140 41 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨824,478,827,7,5832425,49385411402⟩,⟨732,467,742,6,6385654,39537397789⟩,⟨747,484,772,6,7035313,47239265862⟩,⟨699,488,722,5,8111350,46026588046⟩,⟨699,488,758,5,9093555,51819508178⟩]) (by decide +kernel)

theorem gate10at42 : GridCertificate 132140 42 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨761,469,771,6,6700511,43980295384⟩,⟨681,476,697,5,7579480,39891570799⟩,⟨681,476,726,5,8652350,44073775106⟩,⟨640,479,683,4,9271860,44718935058⟩]) (by decide +kernel)

theorem gate10at43 : GridCertificate 132140 43 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨762,456,786,6,7109012,43405868275⟩,⟨710,460,731,5,8181426,41700233722⟩,⟨624,467,658,4,9450165,38518961796⟩]) (by decide +kernel)

theorem gate10at44 : GridCertificate 132140 44 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨744,445,750,6,6338314,36594526407⟩,⟨693,449,729,5,8471237,39224099547⟩,⟨648,452,683,4,9628470,39395128426⟩]) (by decide +kernel)

theorem gate10at45 : GridCertificate 132140 45 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨676,439,694,5,7587132,33014680486⟩,⟨605,422,625,4,8879502,27025982798⟩,⟨633,442,682,4,9806775,37262220722⟩]) (by decide +kernel)

theorem gate10at46 : GridCertificate 132140 46 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨710,425,723,5,7821433,34080095864⟩,⟨618,431,641,4,9218578,30225623039⟩,⟨618,431,680,4,9985080,34909040592⟩]) (by decide +kernel)

theorem gate10at47 : GridCertificate 132140 47 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨694,415,719,5,8013468,31882366233⟩,⟨603,421,634,4,9297918,27885330773⟩,⟨647,419,703,4,10163385,35752161064⟩]) (by decide +kernel)

theorem gate10at48 : GridCertificate 132140 48 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨671,407,677,5,7015940,26272235848⟩,⟨589,352,595,4,7951362,15946719202⟩,⟨631,409,653,4,9393378,28200332380⟩,⟨554,414,583,3,10341690,26519527570⟩]) (by decide +kernel)

theorem gate10at49 : GridCertificate 132140 49 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨674,397,682,5,7102260,25336411730⟩,⟨590,382,599,4,8101514,19489478657⟩,⟨617,400,646,4,9439370,26109750992⟩,⟨542,405,574,3,10519995,24250631612⟩]) (by decide +kernel)

theorem gate10at50 : GridCertificate 132140 50 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨605,392,626,4,8878335,23080007306⟩,⟨530,396,552,3,10698300,20936920067⟩]) (by decide +kernel)

theorem gate10at51 : GridCertificate 132140 51 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨593,384,624,4,9063591,21872763058⟩,⟨553,386,573,3,10876605,21737096633⟩]) (by decide +kernel)

theorem gate10at52 : GridCertificate 132140 52 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨624,373,650,4,9333690,22719445302⟩,⟨542,378,570,3,11054910,20440762376⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid8

section PartP16FenceGrid9
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 2300000
set_option maxRecDepth 32000
namespace Pine71.Credits
open Contact
theorem gate10at53 : GridCertificate 132140 53 10 20850000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨596,367,599,4,7868777,17858990227⟩,⟨530,370,561,3,11233215,18711585046⟩]) (by decide +kernel)

theorem gate11at38 : GridCertificate 132140 38 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨839,445,824,7,5297232,43013314852⟩,⟨757,453,754,6,6149781,39357692212⟩,⟨757,453,772,6,6718123,41735126032⟩,⟨662,463,686,5,7576489,36515911231⟩,⟨707,458,749,5,8736945,44493387122⟩]) (by decide +kernel)

theorem gate11at39 : GridCertificate 132140 39 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨847,430,836,7,5412986,41428165588⟩,⟨737,434,731,6,5787265,33194456807⟩,⟨757,439,759,6,6278995,37397382613⟩,⟨657,426,667,5,6986923,28401456063⟩,⟨687,446,713,5,7984827,37127968965⟩,⟨606,453,642,4,8915250,34110801780⟩]) (by decide +kernel)

theorem gate11at40 : GridCertificate 132140 40 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨742,427,735,6,5783313,32506989680⟩,⟨773,424,770,6,6233769,35975406389⟩,⟨669,434,674,5,6938810,30411754368⟩,⟨669,434,697,5,7788971,33036090517⟩,⟨626,437,650,4,9093555,32636784534⟩]) (by decide +kernel)

theorem gate11at41 : GridCertificate 132140 41 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨753,413,743,6,5760837,31088087658⟩,⟨668,421,675,5,6990918,28570573825⟩,⟨699,418,721,5,7914015,33196000867⟩,⟨610,426,641,4,9271860,29740882721⟩]) (by decide +kernel)

theorem gate11at42 : GridCertificate 132140 42 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨756,401,750,6,5870143,29862231189⟩,⟨660,400,657,5,6463711,23885697977⟩,⟨680,407,688,5,7155755,27854003499⟩,⟨595,415,608,4,8301156,24632184478⟩,⟨595,415,640,4,9450165,27902717722⟩]) (by decide +kernel)

theorem gate11at43 : GridCertificate 132140 43 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨651,388,648,5,6307759,21599391027⟩,⟨664,397,672,5,6913594,24876475546⟩,⟨593,403,599,4,7936968,22259095406⟩,⟨619,401,647,4,9375401,26694996734⟩,⟨544,407,579,3,9628470,25195995170⟩]) (by decide +kernel)

theorem gate11at44 : GridCertificate 132140 44 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨659,381,653,5,6271574,21172887210⟩,⟨671,386,675,5,6816832,23671196089⟩,⟨577,373,584,4,7719613,17595473528⟩,⟨604,391,629,4,8977974,23521321920⟩,⟨531,397,560,3,9806775,21941876931⟩]) (by decide +kernel)

theorem gate11at45 : GridCertificate 132140 45 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨672,375,666,5,6412292,21495563028⟩,⟨590,382,603,4,8201860,20115215192⟩,⟨512,331,527,3,9985080,12562847118⟩]) (by decide +kernel)

theorem gate11at46 : GridCertificate 132140 46 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨591,372,591,4,7603888,18056068638⟩,⟨576,373,604,4,8562186,19155705359⟩,⟨539,376,555,3,10163385,19078074805⟩]) (by decide +kernel)

theorem gate11at47 : GridCertificate 132140 47 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨566,347,562,4,6941351,13651459757⟩,⟨604,361,605,4,7847211,17928897755⟩,⟨604,361,630,4,8889277,19832673880⟩,⟨526,367,552,3,10341690,17793485175⟩]) (by decide +kernel)

theorem gate11at48 : GridCertificate 132140 48 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨590,353,609,4,8348802,17347338635⟩,⟨515,359,531,3,10058127,15388272894⟩,⟨515,359,569,3,10519995,18198524840⟩]) (by decide +kernel)

theorem gate11at49 : GridCertificate 132140 49 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨582,342,578,4,7185995,14199252969⟩,⟨500,299,493,3,8392838,8494077347⟩,⟨503,351,522,3,9925453,14014934892⟩,⟨537,348,582,3,10698300,18046372876⟩]) (by decide +kernel)

theorem gate11at50 : GridCertificate 132140 50 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨481,311,487,3,8699292,8993093313⟩,⟨527,341,546,3,10494703,14728505404⟩,⟨462,345,479,2,10876605,14147348413⟩]) (by decide +kernel)

theorem gate11at51 : GridCertificate 132140 51 11 22935000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨591,329,590,4,7391946,13733703865⟩,⟨493,319,492,3,8554336,9777029077⟩,⟨516,334,534,3,10169564,13301082826⟩,⟨452,338,465,2,11054910,12578793737⟩]) (by decide +kernel)

theorem gate12at41 : GridCertificate 132140 41 12 25020000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨665,357,649,5,5756942,18531763056⟩,⟨676,364,665,5,6130104,20535223425⟩,⟨564,355,559,4,6794635,14394043937⟩,⟨576,374,585,4,7685668,18065957402⟩,⟨576,374,610,4,8722739,20019236189⟩,⟨508,380,539,3,9450165,18200086392⟩]) (by decide +kernel)

theorem gate12at42 : GridCertificate 132140 42 12 25020000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨682,352,665,5,5904089,19108684070⟩,⟨692,351,681,5,6237238,20146645206⟩,⟨571,356,566,4,6908289,14953122031⟩,⟨602,360,606,4,7860413,18195301454⟩,⟨480,334,498,3,9306217,11231400055⟩,⟨526,367,565,3,9628470,18998219846⟩]) (by decide +kernel)

theorem gate12at43 : GridCertificate 132140 43 12 25020000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨697,341,677,5,5885720,18655094125⟩,⟨559,333,549,4,6390865,11984256710⟩,⟨587,351,581,4,7125520,15496653493⟩,⟨587,351,601,4,7995548,16854976317⟩,⟨513,358,525,3,9717376,15018533894⟩,⟨483,361,487,2,9806775,16263215396⟩]) (by decide +kernel)

theorem gate12at44 : GridCertificate 132140 44 12 25020000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨547,327,547,4,6601441,11420361007⟩,⟨572,342,575,4,7240149,14267202674⟩,⟨617,338,625,4,8109566,17143402931⟩,⟨500,349,517,3,9681771,13643020594⟩,⟨500,349,552,3,9985080,15978596147⟩]) (by decide +kernel)

theorem gate12at45 : GridCertificate 132140 45 12 25020000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨568,325,558,4,6502265,11852285909⟩,⟨602,330,593,4,7125753,14271582785⟩,⟨467,325,471,3,8081634,9234990388⟩,⟨521,338,531,3,9781926,13631418845⟩,⟨459,343,468,2,10163385,13226474536⟩]) (by decide +kernel)

theorem gate12at46 : GridCertificate 132140 46 12 25020000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨589,323,593,4,7421278,13619099117⟩,⟨509,330,507,3,8790621,11521048163⟩,⟨509,330,538,3,10341690,13328589657⟩]) (by decide +kernel)

theorem gate12at47 : GridCertificate 132140 47 12 25020000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨584,315,575,4,6737669,11944389211⟩,⟨472,304,467,3,7683979,7814275955⟩,⟨497,322,503,3,8962234,10689705807⟩,⟨497,322,532,3,10439291,12267117444⟩,⟨466,325,483,2,10519995,12707738391⟩]) (by decide +kernel)

theorem gate12at48 : GridCertificate 132140 48 12 25020000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨593,306,583,4,6757617,11605908586⟩,⟨475,301,469,3,7683858,7732618590⟩,⟨487,315,495,3,8811041,9782957025⟩,⟨522,312,546,3,10378649,12251647263⟩,⟨427,320,453,2,10698300,10415425082⟩]) (by decide +kernel)

theorem gate13at43 : GridCertificate 132140 43 13 27105000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨592,306,571,4,6111407,11269208133⟩,⟨610,305,591,4,6478270,12190552430⟩,⟨610,305,600,4,6844909,12653301874⟩,⟨490,317,482,3,7829492,9416397869⟩,⟨490,317,504,3,9115735,10505686645⟩,⟨490,317,533,3,9985080,12037564244⟩]) (by decide +kernel)

theorem gate13at44 : GridCertificate 132140 44 13 27105000000000000 :=
  Biv.tight_grid_sound (xs:=[⟨599,297,578,4,6125206,10895159905⟩,⟨615,295,595,4,6382039,11535951081⟩,⟨477,300,470,3,7557992,7834317069⟩,⟨512,306,514,3,8903136,10248484921⟩,⟨512,306,544,3,10163385,11780867214⟩]) (by decide +kernel)

end Pine71.Credits
end PartP16FenceGrid9
