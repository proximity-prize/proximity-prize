import ProximityPrize.SubmissionLower.Reserve107
import ProximityPrize.SubmissionLower.SimpleGuard107
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 3100000
set_option maxRecDepth 22000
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

open Aster71.Contact.Triple
open Aster71.Step14
open Aster71.Contact.Triple.LineEight
variable {f : Info} {x : Bevel.Window} {sheet : Aster71.Step14.Sheet}

abbrev data14 (H : Form k) (r fam gap parity : ℕ) : Info :=
  ⟨H.totalDegree,Raw.index H,r,fam,gap,parity⟩

theorem Means.standard (hh : PrimeCase fam jets R H) (he : f.gap=0) :
    Means ρ fam E H f := by
  refine ⟨?_, by omega⟩
  simpa only [Info.lane,he,show (2:ℕ)≠0 by decide,Affine.lane,Affine.budget,
    if_neg (show (0:ℕ)≠2 by decide),show (31:ℕ)%2=1 by decide,if_true,
    show (30:ℕ)≤31 by decide] using hh.large

theorem Trace.plain14 {gap : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H)
    (hgate : floorCash (Raw.index H) ≤ cash H.totalDegree (Raw.index H))
    (hcase : (Raw.index H=5 ∧ H.totalDegree=15) ∨ (Raw.index H=7 ∧ 14≤H.totalDegree ∧ H.totalDegree≤17))
    (ht : Clipped.endWeight H≤1)
    (hw : (Banner.width (toE H)=5 ∧ (Raw.index H=5 ∨ H.totalDegree≤14)) ∨
      (Banner.width (toE H)=6 ∧ Raw.index H=7))
    (hs : topSlope H=H.totalDegree+j)
    (hm : Means ρ fam E H (data14 H r 0 gap 0))
    (hc : sheet.check (data14 H r 0 gap 0) j x=true)
    (hl : x.lower ≤ altitude (131071+D.natDegree) H)
    (hr : altitude (131071+D.natDegree) H ≤ x.upper) : False := by
  obtain ⟨htest,_,_,hwin⟩ := Aster71.Step14.Sheet.terms hc
  let f := data14 H r 0 gap 0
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
  have hwin' : x.basic (f.fundFor j x) H.totalDegree (Raw.index H) j sheet.a sheet.w sheet.z sheet.p
      (sheet.tip f) (sheet.edge f) sheet.l sheet.d sheet.c=true := hwin
  rw [Aster71.Step14.Sheet.tip,Aster71.Step14.Sheet.edge,if_pos hz,if_pos hz] at hwin'
  obtain ⟨hguard,hstep,hallow,plan⟩ := Bevel.Window.basic_sound hwin' τ.tight hl hr
    (altitude_degree _ hh.prime.ne_zero)
  obtain ⟨L,hL',hAL,φ,hφ,hff⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have hdue := τ.grant g hh hm  rfl rfl hs (by intro h; cases h) (by intro h; cases h) (fun _ => ht) (by intro h; cases h) (by intro h; cases h) (by intro h; cases h) hμ x
  have hpay := Bevel.Window.licensed hguard hr hdue
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.full_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 (by rw [hz]) (Bevel.index_caps H).2 (by rw [hp]) hs.le (Or.inl hs)
    (bdr:=sheet.fast.cost (Raw.index H) (Banner.width (toE H))) (π:=S.swap sheet.l)
    (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hpay hφ plan charge
  simp only [payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
  obtain ⟨table⟩ := g.table
  have ht' : Clipped.endWeight (toE H)≤1 := by rw [Clipped.base_top];exact ht
  exact rejectSExtra (χ:=f.lane) hh.full table hh.large hgate hm.money hh.band (hh.toAtom.short g.seed)
    hpermit ht' hh.mixed hcase hφ hff ρ h₀ hroof page (Affine.simpleOffer he hq hn hchain)
    τ.tight hstep (fun z hz i j h₁ h₂ => τ.further hh (by clear * - hcase;omega) hμ hφ hallow hy hz h₁ h₂)
end Aster71.Swell
end
