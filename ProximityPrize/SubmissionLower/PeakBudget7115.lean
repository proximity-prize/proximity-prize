import ProximityPrize.SubmissionLower.RowLedger7115
import ProximityPrize.SubmissionLower.PeakNarrowCore7114
import ProximityPrize.SubmissionLower.GapRoll
import ProximityPrize.SubmissionLower.Windows107

set_option linter.all false
set_option maxHeartbeats 3400000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
noncomputable section
namespace Aster71.Swell
open Finset Banner Bevel
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z Q χ : ℕ} {xs : List Node}

structure FullCard (b u Q a w l e c : ℕ) : Prop extends Affine.Basics (Affine.lane 30) b u a w l e where
  gate : floorCash u ≤ cash b u
  supply : ∀ q,start u≤q → q≤Q → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Affine.Mixed (Affine.lane 30) b u a w l e q t (r t)

theorem fullCard (hp : Affine.pageMix (Affine.lane 30) b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hn : u≠5) (hd : u ≤ 3*b)
    (hg : floorCash u ≤ cash b u) (hQ : Q ≤ u)
    (hc : ∀ q, start u ≤ q → q ≤ Q → Prefix.fits a w b u q i x c xs=true) :
    FullCard b u Q a w l e c := by
  obtain ⟨ha,hc'⟩ := Affine.page_basic hp
  refine ⟨ha,hg,fun q hq hk => ⟨bdr u q i x xs,?_,?_⟩⟩
  · have he : ∃ r s : ℕ,2*r+3*s=q ∧ r+s≤b := by
      unfold start at hq
      rw [if_neg hn] at hq
      rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
      · exact ⟨0,q/3,by omega⟩
      · exact ⟨2,q/3-1,by omega⟩
      exact ⟨1,q/3,by omega⟩
    have hpos : 0<q := by unfold start at hq;split at hq <;> omega
    have hr := Prefix.closedBound ha.large ha.residual hb hu hpos (hk.trans hQ) he (hc q hq hk)
    rw [rowSeries_eq _ hpos (Nat.zero_le _),←range_eq_Ico] at hr
    rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
    exact hr
  · intro t ht
    simpa only [bdr,radius,if_neg hn,Affine.laneStride] using
      Affine.bdr_mix ha.positive (hk.trans hQ) ht hc'

def allowance (χ b u g : ℕ) : Stipend :=
  ⟨fun M => if χ=1 then M*178324 else if χ=2 ∧ b<M+g then
    262144+131071*(b+g-u) else 0, fun _ => 0⟩

def fundingScan (χ b u g a w l d c j : ℕ) : ℕ → List Bevel.Window → Bool
  | i, [] => decide (j ≤ i)
  | i, z::zs => decide (z.lower=i) &&
    z.basic (allowance χ b u g) b u g a w w w u u l d c &&
    fundingScan χ b u g a w l d c j (z.upper+1) zs

def CashPlan (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (χ b u g i j : ℕ) :=
  ∀ L,i≤L → L<j → ∃ a w l d c, P a w l d c ∧ ∃ z : Bevel.Window,
    z.lower≤L ∧ L≤z.upper ∧ z.basic (allowance χ b u g) b u g a w w w u u l d c=true
variable {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {g₀ : ℕ}
theorem cashProof (p : P a w l d c) {zs : List Bevel.Window}
    (hs : fundingScan χ b u g₀ a w l d c j i zs=true) :
    CashPlan P χ b u g₀ i j := by
  induction zs generalizing i with
  | nil =>
    simp [fundingScan] at hs
    intro L hl hr
    omega
  | cons z zs ih =>
    simp only [fundingScan,Bool.and_eq_true,decide_eq_true_eq] at hs
    intro L hl hr
    by_cases he : L≤z.upper
    · exact ⟨a,w,l,d,c,p,z,by omega,he,hs.1.2⟩
    exact ih hs.2 _ (by omega) hr

theorem CashPlan.join (p : CashPlan P χ b u g₀ i j) (q : CashPlan P χ b u g₀ j k) :
    CashPlan P χ b u g₀ i k := by
  intro L hl hr
  rcases lt_or_ge L j with h|h
  · exact p L hl h
  exact q L h hr

inductive FlexiblePlan (b u Q i j v : ℕ) : Prop where
  | plain : RegionSlopePlan b u Q i j v v → FlexiblePlan b u Q i j v
  | peak : CashPlan (RegionCard b u Q) 2 b u v i j → FlexiblePlan b u Q i j v
  | paired : CashPlan (RegionCard b u Q) 1 b u v i j →
      CashPlan (FullCard b u Q) 0 b u v i j → FlexiblePlan b u Q i j v
end Aster71.Swell
end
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


variable {Q χ : ℕ}

theorem crest_mark (hh : PrimeCase fam jets R H)
    (hs : topSlope H=H.totalDegree+v)
    (hp : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) :
    (allowance 2 H.totalDegree (Raw.index H) v).met
      (altitude (131071+h) H) h μ := by
  intro M
  simp only [allowance,show (2:ℕ)≠1 by decide,if_false,true_and,Nat.zero_mul,Nat.add_zero]
  split
  next hm =>
    obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hh.prime.ne_zero)
      (fun y => Finsupp.weight slope y)
    have ht : Finsupp.weight slope x = topSlope H := he.symm
    have ha : x.degree ≤ H.totalDegree := le_totalDegree hx
    have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
    have hz := ht.trans hs
    rw [slope_eq,deg_eq] at hz
    rw [deg_eq] at ha
    rw [ord_eq] at hw
    have hl : H.totalDegree+v-Raw.index H ≤ x.degree := by rw [deg_eq];omega
    exact (Nat.add_le_add_left (Nat.mul_le_mul (Nat.le_add_right ..) hl) _).trans
      (crest_bound (grid_inj ρ) IRSProfile.card_index hp hx ht (by omega : x 0 < M) _)
  exact Nat.zero_le _


theorem Trace.haltBaseCash (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hs : topSlope H=H.totalDegree+v)
    (hp : CashPlan (RegionCard H.totalDegree (Raw.index H) Q) χ H.totalDegree (Raw.index H) v i j)
    (hw : Banner.width (toE H) ≤ Q)
    (hi : i ≤ altitude (131071+D.natDegree) H)
    (hj : altitude (131071+D.natDegree) H < j)
    
    (hr : ∀ {μ : I → ℕ}, (∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
      (allowance χ H.totalDegree (Raw.index H) v).met
        (altitude (131071+D.natDegree) H) D.natDegree μ) : False := by
  obtain ⟨a,w,l,d₀,c,p,x,hl,hh',hx⟩ := hp _ hi hj
  obtain ⟨hguard,he,hallow,plan⟩ := Bevel.Window.basic_sound hx τ.short hl hh'
    (altitude_degree _ hh.prime.ne_zero)
  obtain ⟨r,hr',hs'⟩ := p.supply _ (full_width hh hu) hw
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have hpay := Bevel.Window.licensed hguard hh' (hr hμ)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.full_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hs.le (Or.inl hs)
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
    hpay hφ plan hr'
  simp only [payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs' n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

theorem Trace.haltFullCash (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hs : topSlope H=H.totalDegree+v)
    (hp : CashPlan (FullCard H.totalDegree (Raw.index H) Q) χ H.totalDegree (Raw.index H) v i j)
    (hw : Banner.width (toE H) ≤ Q)
    (hi : i ≤ altitude (131071+D.natDegree) H)
    (hj : altitude (131071+D.natDegree) H < j)
    (money : Affine.budget (Affine.lane 30) H.totalDegree (Raw.index H)<(hits fam jets H).card)
    (hr : ∀ {μ : I → ℕ}, (∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i)) →
      (allowance χ H.totalDegree (Raw.index H) v).met
        (altitude (131071+D.natDegree) H) D.natDegree μ) : False := by
  obtain ⟨a,w,l,d₀,c,p,x,hl,hh',hx⟩ := hp _ hi hj
  obtain ⟨hguard,he,hallow,plan⟩ := Bevel.Window.basic_sound hx τ.short hl hh'
    (altitude_degree _ hh.prime.ne_zero)
  obtain ⟨r,hr',hs'⟩ := p.supply _ (full_width hh hu) hw
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  have hpay := Bevel.Window.licensed hguard hh' (hr hμ)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.full_vault hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hs.le (Or.inl hs)
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index
    hpay hφ plan hr'
  simp only [payAt,Sprig.supplement,Nat.sub_zero,Nat.mul_zero,zero_mul,add_zero] at hy
  obtain ⟨table⟩ := g.table
  exact rejectBExtra (χ:=30) hh.full table hh.large p.gate money hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs' n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

theorem Trace.haltFlexible (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : FlexiblePlan H.totalDegree (Raw.index H) Q i j v)
    (hw : Banner.width (toE H) ≤ Q)
    (hi : i ≤ altitude (131071+D.natDegree) H)
    (hj : altitude (131071+D.natDegree) H < j)
    (hv : topSlope H-H.totalDegree=v) : False := by
  have hs := (slope_range H).1
  have ht : topSlope H=H.totalDegree+v := by omega
  cases hp with
  | plain p => exact τ.haltRegionSlope g hh hu p hw hi hj hv.ge hv.le
  | peak p => exact τ.haltBaseCash g hh hu ht p hw hi hj (crest_mark hh ht)
  | paired p q =>
    by_cases hz : ∃ z ∈ fam.labels,eval (jets z) (toE H) ≠ 0
    · obtain ⟨z,hz,hz'⟩ := hz
      obtain ⟨J,hc,hs'⟩ := chosen ρ fam hz
      refine τ.haltBaseCash g hh hu ht p hw hi hj ?_
      intro μ hμ M
      simp only [allowance,if_true,Nat.zero_mul,Nat.add_zero]
      exact Bevel.unmarked (grid_inj ρ) ((Polynomial.natDegree_map_le ..).trans (τ.fits z hz))
        hs' hc hμ (fun he => hz' (read_zero.mpr he)) M
    have money : 250219999999999999 < (hits fam jets H).card := by
      push Not at hz
      refine lt_of_lt_of_le (show 250219999999999999 < fam.labels.card by
        rw [←g.seed.count];decide) (Finset.card_le_card ?_)
      intro z hz'
      exact mem_filter.mpr ⟨hz',hz z hz'⟩
    refine τ.haltFullCash g hh hu ht q hw hi hj ?_ ?_
    · simpa only [Affine.lane,Affine.budget,show ¬ (30:ℕ)%2=1 by decide,
        if_false,show 30≤(30:ℕ) by decide,if_true,show (30:ℕ)≠31 by decide] using money
    intro μ hμ M
    simp [allowance]

end Aster71.Swell
end

noncomputable section
namespace Aster71.Swell

def WidePlan (b u Q i j : ℕ) := ∀ g ≤ u, FlexiblePlan b u Q i j g

theorem WidePlan.of_region {b u Q i j : ℕ} (p : RegionPlan b u Q i j) :
    WidePlan b u Q i j := by
  intro v hv
  apply FlexiblePlan.plain
  intro h L g hh hd hi hj hg hk
  exact p h L g hh hd hi hj (Nat.zero_le _) (hk.trans hv)

end Aster71.Swell
end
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


theorem Trace.haltWide {Q : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : WidePlan H.totalDegree (Raw.index H) Q i j)
    (hw : Banner.width (toE H) ≤ Q)
    (hi : i ≤ altitude (131071+D.natDegree) H)
    (hj : altitude (131071+D.natDegree) H < j) : False := by
  have ⟨hlo,hhi⟩ := slope_range H
  exact τ.haltFlexible g hh hu (hp _ (by omega)) hw hi hj rfl

end Aster71.Swell
end
