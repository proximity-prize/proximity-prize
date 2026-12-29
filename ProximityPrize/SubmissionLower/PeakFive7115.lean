import ProximityPrize.SubmissionLower.Windows107
import ProximityPrize.SubmissionLower.SimpleGuard107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 48000000
set_option maxRecDepth 60000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell

open Finset
open scoped Classical
variable {a b c d e h i j l m n p q r s t u v w : ℕ}

open MvPolynomial Module Koala73.Geometry Koala73.Loom
open Layers Raw Census Contact Banner Tests
open ProximityPrize.Benchmark Koala73.Protocol
open scoped Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {fam : Family} {ρ : K →+* k} {z : K}
  {R H : Form k} {D : Polynomial k} {S : Axis k} {δ γ : ℕ}
  {μ : I → ℕ} {J : Finset I} {P : Polynomial k}

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  [CharP k 2130706433] [CharP E 2130706433] [Infinite E]
  {φ : MvPolynomial Coord E →ₐ[E] Φ}
  {y : Polynomial Φ}

local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "jets" => fieldJet E ρ fam


open Clipped Bevel


open Aster71.Step14

variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}



/-- A top-slope monomial of degree t has first exponent 2*t−19.
Keep its degree and the precision threshold together. -/
def fifthStipend (t : ℕ) : Bevel.Stipend :=
  ⟨fun M => if 2*t < M+19 then 262144+132078*t else 0, fun _ => t⟩

private theorem degree_pay {s : Shape} (ht : Finsupp.weight slope s = topSlope H)
    (hs : topSlope H = 19) (ha : s∈H.support) (hd : D.natDegree≤1007)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    (fifthStipend s.degree).met (altitude (131071+D.natDegree) H) D.natDegree μ := by
  intro M
  simp only [fifthStipend]
  split
  next h =>
    have hx : s 0 < M := by
      have he := ht.trans hs
      rw [slope_eq,deg_eq] at he
      rw [deg_eq] at h
      omega
    have hh := crest_bound (grid_inj ρ) IRSProfile.card_index hp ha ht hx (131071+D.natDegree)
    calc
      _ = 262144+(131071+D.natDegree)*s.degree+s.degree*(1007-D.natDegree) := by
        rw [Nat.mul_sub_left_distrib]
        have hy := Nat.mul_le_mul_left s.degree hd
        have he : 132078*s.degree+s.degree*D.natDegree =
            (131071+D.natDegree)*s.degree+s.degree*1007 := by ring
        omega
      _ ≤ _ := Nat.add_le_add_right hh _
  exact Nat.zero_le _

private abbrev routeFive (H : Form k) : Info := ⟨H.totalDegree,Raw.index H,3,0,0,0⟩

private theorem Trace.stopFive (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hb : H.totalDegree=15) (hu : Raw.index H=5)
    (hs : topSlope H=19) {s : Shape} (hsupp : s∈H.support) (ht : Finsupp.weight slope s=topSlope H)
    (htest : sheet.simple (routeFive H)=true)
    (hwin' : x.basic (fifthStipend s.degree) H.totalDegree (Raw.index H) 4 sheet.a sheet.w sheet.z sheet.p
      (Raw.index H) (Raw.index H) sheet.l sheet.d sheet.c=true)
    (hl : x.lower ≤ altitude (131071+D.natDegree) H)
    (hr : altitude (131071+D.natDegree) H ≤ x.upper) : False := by
  let f := routeFive H
  have hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H) := by
    rw [hu,hb]
    decide +kernel
  have hcase : (Raw.index H=5 ∧ H.totalDegree=15) ∨
      (Raw.index H=7 ∧ 14≤H.totalDegree ∧ H.totalDegree≤17) := .inl ⟨hu,hb⟩
  have hw : (Banner.width (toE H)=5 ∧ (Raw.index H=5 ∨ H.totalDegree≤14)) ∨
      (Banner.width (toE H)=6 ∧ Raw.index H=7) := by
    have low := Plane.mixed_width (hh.mixed hu)
    have up := (Banner.width_bound (toE H)).trans hh.full.index.le
    exact .inl ⟨by omega,.inl hu⟩
  have hc : Clipped.endWeight H ≤ 1 := by
    refine Finset.sup_le fun x hx => ?_
    have hh : Contact.ord x ≤ 5 := (show Contact.ord x ≤ Raw.index H from
      Finset.le_sup (f:=Finsupp.weight Fin.val) hx).trans hu.le
    rw [Clipped.tag_eq]
    rw [ord_eq] at hh
    omega
  have hsl : topSlope H=H.totalDegree+4 := by omega
  change sheet.simple f=true at htest
  simp only [Aster71.Step14.Sheet.simple,Bool.and_eq_true,decide_eq_true_eq] at htest
  obtain ⟨⟨⟨⟨hf,hb,ha,hlt,he,hw₁,hw₂,hb₁,hu,hz,hp,hpermit⟩,hchain⟩,h5⟩,h6⟩ := htest
  have page : Affine.Basics (Affine.lane f.lane) H.totalDegree (Raw.index H) sheet.a sheet.w sheet.l sheet.d :=
    ⟨hf,hb,ha,hlt,he,hw₁,hw₂⟩
  have hq : Banner.width (toE H)≤Raw.index H := (Banner.width_bound _).trans hh.full.index.le
  have charge : ∑ t ∈ range (sheet.w+1), Banner.increment sheet.a sheet.w H.totalDegree
      (Raw.index H) (Banner.width (toE H)) t*sheet.fast.cost (Raw.index H) (Banner.width (toE H)) t ≤ sheet.c := by
    have ha' : ∃ c d : ℕ,2*c+3*d=Banner.width (toE H) ∧ c+d ≤ H.totalDegree := by
      rcases hw with ⟨h,_⟩|⟨h,_⟩
      · exact ⟨1,1,by omega,by omega⟩
      exact ⟨0,2,by omega,by omega⟩
    have hplan := ordinaryPlan_sound hw₁ hw₂ hb₁ hu hq ha'
    have hpos : 0<Banner.width (toE H) := by clear * - hw;omega
    refine Nodes.bound hplan hpos ?_
    rcases hw with ⟨hh',h'⟩|⟨hh',h'⟩
    · rw [hh']
      rw [if_pos h'] at h5
      exact h5
    rw [hh']
    rw [if_pos h'] at h6
    exact h6
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.basic_sound hwin' τ.tight hl hr
    (altitude_degree _ hh.prime.ne_zero)
  obtain ⟨L,hL',hAL,φ,hφ,hff⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have hdue := degree_pay ht hs hsupp τ.short hμ
  have hpay := Bevel.Window.licensed hguard hr hdue
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.full_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (by rw [hz]) (Bevel.index_caps H).2 (by rw [hp]) hsl.le (Or.inl hsl)
    (bdr:=sheet.fast.cost (Raw.index H) (Banner.width (toE H))) (π:=S.swap sheet.l)
    (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
  simp only [payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
  obtain ⟨table⟩ := g.table
  have ht' : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top];exact hc
  exact rejectSExtra (χ:=f.lane) hh.full table hh.large hgate (by simpa [f,routeFive,Info.lane,Affine.lane,Affine.budget] using hh.large) hh.band (hh.toAtom.short g.seed)
    hpermit ht' hh.mixed hcase hφ hff ρ h₀ hroof page (Affine.simpleOffer he hq hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂ => τ.further hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)

private def fiveSheet : Aster71.Step14.Sheet :=
  ⟨1703647,818400,818400,818400,0,17999950,21709,95612493310039504651260056,5760483,0,⟨88972089,[⟨1,88972581⟩,⟨2,88973072⟩,⟨3,88973563⟩,⟨2810,90364117⟩,⟨5783,90364117⟩,⟨8921,90364117⟩,⟨12221,90650925⟩,⟨15686,91114136⟩,⟨17050,91333092⟩,⟨19314,91741582⟩,⟨23106,92549770⟩,⟨27062,93554448⟩,⟨31181,94770122⟩,⟨35464,96210662⟩,⟨39911,97888287⟩,⟨44521,99813179⟩,⟨49295,101994580⟩,⟨54233,104439576⟩,⟨59334,107152900⟩,⟨64599,110138570⟩,⟨70028,113398496⟩,⟨75620,116932464⟩,⟨81376,120740208⟩,⟨87296,124819783⟩,⟨93379,129167630⟩,⟨99627,133781655⟩,⟨106037,138655578⟩,⟨112612,143787265⟩,⟨119350,149170564⟩,⟨126252,154801558⟩,⟨133317,160674717⟩,⟨140547,166787081⟩,⟨147939,173131601⟩,⟨155496,179706501⟩,⟨163216,186505906⟩,⟨171100,193526755⟩,⟨179148,200765338⟩,⟨187359,208217257⟩,⟨195734,215880142⟩,⟨204273,223750939⟩,⟨212975,231825872⟩,⟨221841,240103211⟩,⟨230871,248580493⟩,⟨240064,257254486⟩,⟨249421,266124006⟩,⟨258942,275187084⟩,⟨268626,284440938⟩,⟨278474,293884826⟩,⟨288486,303517180⟩,⟨298661,313335577⟩,⟨309001,323340598⟩,⟨319503,333528083⟩,⟨330170,343899775⟩,⟨341000,354452650⟩]⟩,⟨0,[]⟩⟩
private def five14 : Bevel.Window := ⟨1966065,2043999,395888,1655157,34360,257469324962818736513272,10,1932132698173664885244,495570397289667914921,103187018487668261⟩
private def five15 : Bevel.Window := ⟨1966065,2043999,395888,1636159,32740,257637292571995757094540,12,687777979277759797140,522935745009409690730,39354971653619374⟩

private theorem five_sheet_ok : fiveSheet.simple ⟨15,5,3,0,0,0⟩=true := by decide +kernel

private theorem win14 : five14.basic (fifthStipend 14) 15 5 4 fiveSheet.a fiveSheet.w
    fiveSheet.z fiveSheet.p 5 5 fiveSheet.l fiveSheet.d fiveSheet.c=true := by decide +kernel

private theorem win15 : five15.basic (fifthStipend 15) 15 5 4 fiveSheet.a fiveSheet.w
    fiveSheet.z fiveSheet.p 5 5 fiveSheet.l fiveSheet.d fiveSheet.c=true := by decide +kernel

theorem Trace.haltFive (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hb : H.totalDegree=15) (hu : Raw.index H=5)
    (hs : topSlope H-H.totalDegree=4)
    (hl : 1966065 ≤ altitude (131071+D.natDegree) H)
    (hr : altitude (131071+D.natDegree) H < 2044000) : False := by
  have hsl : topSlope H=19 := by omega
  obtain ⟨s,ha,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope s = topSlope H := he.symm
  have hd : s.degree=14 ∨ s.degree=15 := by
    have hm : s.degree ≤ H.totalDegree := le_totalDegree ha
    have hw : ord s ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) ha
    have hz := ht.trans hsl
    rw [slope_eq] at hz
    rw [ord_eq] at hw
    omega
  have hp : fiveSheet.simple (routeFive H)=true := by
    rw [routeFive,hb,hu]
    exact five_sheet_ok
  rcases hd with h|h
  · exact τ.stopFive (x:=five14) g hh hb hu hsl ha ht hp (by rw [hb,hu,h];exact win14) hl
      (Nat.le_of_lt_succ hr)
  · exact τ.stopFive (x:=five15) g hh hb hu hsl ha ht hp (by rw [hb,hu,h];exact win15) hl
      (Nat.le_of_lt_succ hr)
end Aster71.Swell
end
