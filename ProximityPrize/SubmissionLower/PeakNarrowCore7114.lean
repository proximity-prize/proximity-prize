import ProximityPrize.SubmissionLower.PeakVariableHalt7114
import ProximityPrize.SubmissionLower.LinearGraph
import ProximityPrize.SubmissionLower.RowLedger7115
import ProximityPrize.SubmissionLower.RowNodes
set_option linter.all false
section
set_option autoImplicit false
set_option maxHeartbeats 2700000
set_option maxRecDepth 30000
set_option linter.all false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
open Layers Raw Census Swell Biv Banner
open scoped Classical Pointwise

variable {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
variable {L₀ L₁ t₀ δ X₀ g g₀ g₁ lo hi : ℕ}

theorem floorAllowed (ha : allowed (131071+lo) j m e) (hl : L≤j) (hh : h≤1007) (ht : lo≤h) :
    allowed (131071+h) L m e := by
  have hx := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-(131071+lo) by omega)
  exact ⟨by omega,(Nat.add_le_add hx hl).trans ha.2⟩

theorem heightLine (hh : h≤1007) (hs : hi≤1007) (ht : lo≤1007) (hline : OnLine p q lo h hi)
    (hi' : i=131071*b ∨ 132078*b≤ i) :
    OnLine p q (max i ((131071+lo)*b)) (max i ((131071+h)*b)) (max i ((131071+hi)*b)) := by
  rcases hi' with ha|ha
  · rw [ha,max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..)),
      max_eq_right (Nat.mul_le_mul_right b (Nat.le_add_right ..))]
    exact ((OnLine.fixed p q 131071).add hline).right b
  · have hj {k : ℕ} (he : k≤1007) := (Nat.mul_le_mul_right b (show 131071+k≤132078 by omega)).trans ha
    rw [max_eq_left (hj ht),max_eq_left (hj hh),max_eq_left (hj hs)]
    exact OnLine.fixed ..

theorem GoodB.between (hhi : hi≤1007) (hs : allowed (131071+lo) j m e)
    (hstart : i=131071*b ∨ 132078*b≤ i) (hj : max i (132078*b)≤j)
    (h₀ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+lo)*b)) lo) (h₁ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+hi)*b)) hi)
    (h₂ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j lo) (h₃ : GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j hi)
    (ht : lo≤h) (hh : h≤hi) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights ht hh
  have hh₀ := (max_le hl hd)
  have hhh := hh.trans hhi
  have hll := ht.trans hhh
  have hx := floorAllowed hs (hh₀.trans hr) hhh ht
  have hy := floorAllowed hs le_rfl hhh ht
  have hbound {k : ℕ} (hk : k≤1007) : max i ((131071+k)*b) ≤ j :=
    (max_le_max_left i (Nat.mul_le_mul_right b (show 131071+k≤132078 by omega))).trans hj
  have hA := GoodB.linear hp (heightLine hhh hhi hll hq hstart) hq
    (floorAllowed hs (hbound hll) hll le_rfl) hx
    (floorAllowed hs (hbound hhi) hhi (ht.trans hh)) h₀ h₁
  have hB := GoodB.linear hp (OnLine.fixed p q j) hq
    (floorAllowed hs le_rfl hll le_rfl) hy
    (floorAllowed hs le_rfl hhi (ht.trans hh)) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact GoodB.linear hp hr' (OnLine.fixed r s h) hx (floorAllowed hs hr hhh ht) hy hA hB

def Ticket.rangeTest (lo hi b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ 132078*b≤ i) ∧ max i (132078*b)≤j ∧
    e*(j+178324-(131071+lo))+j+131071*(a-b)≤m*178324) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+lo)*b)) lo && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i ((131071+hi)*b)) hi &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j lo && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j hi &&
    ticketMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.rangeSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.rangeTest lo hi b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hs : hi≤1007) (htop : lo≤h) (hup : h≤hi) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [rangeTest,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have hh := hup.trans hs
  have ha : allowed (131071+lo) j m e := ⟨by omega,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-(131071+lo) by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,floorAllowed ha hr hh htop,
    ticketMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.between hs ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) htop hup hl hr hd⟩

def HeightCover (lo hi b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ : ℕ) :=
  ∀ h L g,lo≤h → h≤hi → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsB b u a w z q₀ t₀ r₀ l d c g L h

def heightPack (lo hi b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.rangeTest lo hi b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      heightPack lo hi b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem heightAgree (hs : hi≤1007) {xs : List Ticket}
    (hx : heightPack lo hi b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    HeightCover lo hi b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [heightPack,decide_eq_true_eq] at hx
    intro h L g ht hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [heightPack,Bool.and_eq_true] at hx
    intro h L g ht hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.rangeSound hg hk hx.1 hs ht hh hl he hd
    exact ih hx.2 h L g ht hh hd (by omega) hr hg hk


theorem heightJoin {k : ℕ}
    (p : HeightCover 0 k b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (q : HeightCover k 1007 b u a w z q₀ t₀ r₀ l d c i j g₀ g₁) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  intro h L g hh
  rcases le_total h k with hk | hk
  · exact p h L g (Nat.zero_le _) hk
  exact q h L g hk hh

end Aster71.Bevel
end
end


namespace Aster71.Swell
open Bevel

def SizedCoverage (P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop) (b u i j g₀ g₁ : ℕ) :=
  ∀ h L g, h≤1007 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    ∃ a w l d c, P a w l d c ∧ FundsB b u a w w w u u l d c g L h

theorem SizedCoverage.of_card {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop}
    {b u a w l d c i j g₀ g₁ : ℕ} (p : P a w l d c)
    (hs : Bevel.Coverage b u a w w w u u l d c i j g₀ g₁) :
    SizedCoverage P b u i j g₀ g₁ :=
  fun h L g hh hd hi hj hg hk => ⟨a,w,l,d,c,p,hs h L g hh hd hi hj hg hk⟩

theorem SizedCoverage.join {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {b u i j k g₀ g₁ : ℕ}
    (lo : SizedCoverage P b u i j g₀ g₁) (hi : SizedCoverage P b u j k g₀ g₁) :
    SizedCoverage P b u i k g₀ g₁ := by
  intro h L g hh hd hl hk hg hu
  by_cases hj : L<j
  · exact lo h L g hh hd hl hj hg hu
  exact hi h L g hh hd (by omega) hk hg hu

theorem SizedCoverage.stack {P : ℕ → ℕ → ℕ → ℕ → ℕ → Prop} {b u i j g₀ g₁ g₂ : ℕ}
    (lo : SizedCoverage P b u i j g₀ g₁) (hi : SizedCoverage P b u i j (g₁+1) g₂) :
    SizedCoverage P b u i j g₀ g₂ := by
  intro h L g hh hd hl hj hg hu
  by_cases ht : g≤g₁
  · exact lo h L g hh hd hl hj hg ht
  exact hi h L g hh hd hl hj (by omega) hu

end Aster71.Swell
section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option linter.all false
set_option autoImplicit false
namespace Aster71.Swell
open Finset
variable {a b c d e i l q u w x : ℕ} {xs : List Node}

/-- Count coefficients using the actual width. Charge a smaller root
multiplicity when a linear equation has full plane width seven. -/
structure NarrowFour (b u a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q, 5≤q → q≤u → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),Banner.increment a w b u q t*r t)≤c ∧
      ∀ t≤w, Mixed b u a w l e (min 4 q) t (r t)

def narrowFourCheck (a w b u q i x c : ℕ) (xs : List Node) :=
  match (ordinaryPlan a w b u q).quickList (paidRows a w b u q) w u (min 4 q) 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

theorem narrowFourCard (hp : pageMix b u a w l e i x xs=true)
    (hb : b ≤ a) (hu : u ≤ w) (hd : u ≤ 3*b)
    (hc : ∀ q, 5 ≤ q → q ≤ u → narrowFourCheck a w b u q i x c xs=true) :
    NarrowFour b u a w l e c := by
  obtain ⟨ha,hc'⟩ := page_basic hp
  refine ⟨ha,fun q hq hk => ⟨bdr u (min 4 q) i x xs,?_,fun t ht =>
    bdr_mix ha.positive ((min_le_right ..).trans hk) ht hc'⟩⟩
  have he : ∃ c d : ℕ, 2*c+3*d=q ∧ c+d ≤ b := by
    rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
    · exact ⟨0,q/3,by omega⟩
    · exact ⟨2,q/3-1,by omega⟩
    exact ⟨1,q/3,by omega⟩
  have hh := hc q hq hk
  unfold narrowFourCheck at hh
  split at hh
  · contradiction
  rename_i v hv
  rw [decide_eq_true_eq] at hh
  rw [range_eq_Ico]
  exact (RowPlan.quickList_sound (ordinaryPlan_sound ha.large ha.residual hb hu hk he) (paidRows_clear ha.large ha.residual hb hu hk he)
    (Nat.zero_le _) (by omega : 0<min 4 q) hv).trans hh


def LinearBand (b u j : ℕ) :=
  SizedCoverage (NarrowFour b u) b u (131071*b) j 0 u
end Aster71.Swell
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 950000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Deck
open Gauge
open Pool
open Finset Module
open scoped Classical Pointwise

variable {E Φ : Type} [Field E] [Field Φ] [Algebra E Φ]
  {S T U V W A B : Submodule E Φ} {f g h : Polynomial Φ}
  {a b c d e i j k l m n p q r s t : ℕ}
  {x y z : Φ}

variable {v : Scale Φ} {q₀ q₁ μ η α β γ ω τ κ r₀ : ℚ} {δ : Derivation ℤ Φ Φ}

open MvPolynomial Koala73.Geometry
local notation "Coord" => Fin 4
variable {φ : MvPolynomial Coord E →ₐ[E] Φ} {u : Coord → E}
  {P Q H : MvPolynomial Coord E}
  {D : Derivation ℤ (MvPolynomial Coord E) (MvPolynomial Coord E)}

variable {w₁ w₂ : Coord → ℕ} {w w' : ℕ} {B₀ : Box Coord}

open Koala73.Protocol
open Layers Census

variable {ι : Coord} {ν : Coord →₀ ℕ}

variable {d₀ : Derivation ℤ E E} {D₀ δ₀ η₀ : Derivation ℤ Φ Φ}

variable {family : Family} {J : K → Coord → E} {I₀ : Finset K} {ξ : K →+* E}
    {B₁ : Box Coord} {u₀ : E} {b₀ u₁ : ℕ} {r₁ : Rate} {basis : family.Basis}

open Tests
variable {k₀ : Type} [Field k₀] [Algebra (Polynomial k₀) E]
  [IsFractionRing (Polynomial k₀) E] [Infinite E] [CharP E 2130706433]
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k₀) E)

theorem selectRegularFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 4 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < shared l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans (by omega))
  have hRadius : radius u₁=1 := by rcases h₇ with rfl|rfl <;> decide
  rw [hRadius] at hu
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' : Banner.width H*n<6*2*(k+1) := by
    by_cases hhW : Banner.width H≤4
    · rw [min_eq_right hhW] at hu
      omega
    · rw [min_eq_left (by omega : 4≤Banner.width H)] at hu
      exact (Nat.mul_le_mul_right n hW).trans_lt (by omega)
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectFacetFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hx : floorCash u₁≤cash b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<18000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : min 4 (Banner.width H)*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((cash b u₁:ℚ)+18) < sharpened l k μ τ (price b u₁ a w)
      (price b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hφ hf
  have hW : Banner.width H ≤ 7 := (Banner.width_bound H).trans (hh.index.le.trans (by omega))
  have hRadius : radius u₁=1 := by rcases h₇ with rfl|rfl <;> decide
  rw [hRadius] at hu
  have hv : Plane.Multiplicity φ δ 2 := Plane.linear_multiplicity hφ hf hsep hd htop hmix
  have hv' : Banner.width H*n<6*2*(k+1) := by
    by_cases hhW : Banner.width H≤4
    · rw [min_eq_right hhW] at hu
      omega
    · rw [min_eq_left (by omega : 4≤Banner.width H)] at hu
      exact (Nat.mul_le_mul_right n hW).trans_lt (by omega)
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hv' h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [hB.price_eq,hB.price_eq] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectNarrowFour (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : income b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (h₇ : u₁=6 ∨ u₁=7) (htop : Clipped.endWeight H≤1) (hmix : pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (min 4 (Banner.width H)) n r)
    (hd : d≤1007) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47253*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (selectRegularFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectFacetFour hh g hn page.floor hp hr h₇ htop hmix hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47253:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Aster71.Swell
end
end
set_option linter.all false
set_option Elab.async false
section SeventhHalt
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1800000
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

theorem mixed_width_five {F : MvPolynomial Coord E} (hm : pderiv 2 (pderiv 3 F)≠0) :
    5 ≤ Banner.width F := by
  have hi := mem_vars_iff_degreeOf_ne_zero.mpr (Plane.degree_if_partial hm)
  obtain ⟨ν,hν,h⟩ := (mem_vars_iff_mem_support 2).mp hi
  have hh : ν+Finsupp.single 3 1∈F.support := by
    rw [MvPolynomial.mem_support_iff] at hν ⊢
    rw [coeff_pderiv] at hν
    exact left_ne_zero_of_mul hν
  have ht := Koala73.Loom.highest Banner.scale F _ hh
  change Banner.tail _ ≤ Banner.width F at ht
  rw [Banner.tail_eq] at ht
  simp [Finsupp.single_apply] at ht
  have := Finsupp.mem_support_iff.mp h
  omega

theorem Trace.haltFlexibleNarrowFour (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (h₇ : Raw.index H=6 ∨ Raw.index H=7)
    (htop : Clipped.endWeight (toE H) ≤ 1)
    (hmix : pderiv 2 (pderiv 3 (toE H))≠0)
    (h1007 : D.natDegree ≤ 1007)
    (hp : LinearBand H.totalDegree (Raw.index H) j)
    (hj : altitude (131071+D.natDegree) H < j) : False := by
  let d := 131071+D.natDegree
  have ⟨hlo,hhi⟩ := slope_range H
  have hm := altitude_degree d hh.prime.ne_zero
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) h1007 hm
      ((Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hm) hj (Nat.zero_le _) (by omega)
  rw [Nat.add_sub_of_le hlo] at hS hS'
  have hq := (Banner.width_bound (toE H)).trans hh.full.index.le
  obtain ⟨r,hr,hs⟩ := p.supply _ (mixed_width_five hmix) hq
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectNarrowFour hh.full table hh.large hh.band (hh.toAtom.short g.seed) h₇ htop hmix hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) (h1007.trans (by decide)) he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)


end Aster71.Swell
end
end SeventhHalt
end

section
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 36000000
set_option backward.isDefEq.respectTransparency false
/- Finish the short-height certificates before opening the two region
branches, limiting the number of simultaneous interpolation checks. -/
noncomputable section
namespace Aster71.Swell
open Finset Banner Bevel
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z Q : ℕ} {xs : List Node}

/-- The sample bound needs the actual width of the selected form only. -/
structure RegionCard (b u Q a w l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,start u≤q → q≤Q → ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),increment a w b u q t*r t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (r t)

theorem regionCard (h : pageMix b u a w l e i x xs=true)
    (hQ : Q ≤ u) (hs : ∀ q,start u≤q → q≤Q → rowSeries (count a w b u q) w u q 0 i x xs ≤ c) :
    RegionCard b u Q a w l e c := by
  obtain ⟨ha,hc⟩ := page_basic h
  refine ⟨ha,fun q hq hk => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha.positive (hk.trans hQ) ht hc⟩⟩
  have hp : 0<q := by unfold start at hq;split at hq <;> omega
  have hv := hs q hq hk
  rw [rowSeries_eq _ hp (Nat.zero_le _),←range_eq_Ico] at hv
  rw [total_eq ha.large ha.residual,total,Contact.loop_eq]
  exact hv

theorem plainRegion (hp : pageMix b u a w l e i x xs=true) (hb : b ≤ a) (hu : u ≤ w)
    (hs : 2 ≤ start u) (hd : u ≤ 3*b)
    (hQ : Q ≤ u) (hc : ∀ q, start u ≤ q → q ≤ Q → Prefix.fits a w b u q i x c xs=true) :
    RegionCard b u Q a w l e c := by
  have hp' := hp
  simp only [pageMix,Bool.and_eq_true,decide_eq_true_eq] at hp'
  obtain ⟨⟨_,_,_,_,_,ha,ht⟩,_⟩ := hp'
  refine regionCard hp hQ ?_
  intro q hq hk
  refine Prefix.closedBound ha ht hb hu (by omega) (hk.trans hQ) ?_ (hc q hq hk)
  rcases (show q%3=0 ∨ q%3=1 ∨ q%3=2 by omega) with h|h|h
  · exact ⟨0,q/3,by omega⟩
  · exact ⟨2,q/3-1,by omega⟩
  exact ⟨1,q/3,by omega⟩

/-- Cover the half-open altitude interval from i through j - 1, for widths at most Q. -/
def RegionSlopePlan (b u Q i j g₀ g₁ : ℕ) :=
  SizedCoverage (RegionCard b u Q) b u i j g₀ g₁

def RegionPlan (b u Q i j : ℕ) := RegionSlopePlan b u Q i j 0 u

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

theorem Trace.haltRegionSlope {Q g₀ g₁ : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : RegionSlopePlan H.totalDegree (Raw.index H) Q i j g₀ g₁)
    (hw : Banner.width (toE H) ≤ Q)
    (hi : i ≤ altitude (131071+D.natDegree) H)
    (hj : altitude (131071+D.natDegree) H < j)
    (hg : g₀≤topSlope H-H.totalDegree) (hk : topSlope H-H.totalDegree≤g₁) : False := by
  let d := 131071+D.natDegree
  have ⟨hlo,hhi⟩ := slope_range H
  obtain ⟨a,w,l,d₀,c,p,L₀,L₁,m,e,δ,hS,hS',he,hallow,hF⟩ :=
    hp D.natDegree (altitude d H) (topSlope H-H.totalDegree) τ.short
      (altitude_degree d hh.prime.ne_zero) hi hj hg hk
  rw [Nat.add_sub_of_le hlo] at hS hS'
  obtain ⟨r,hr,hs⟩ := p.supply _ (full_width hh hu) hw
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨n,hn,y,hy,hroof,h₀⟩ := Bevel.interpolateFull hh.toAtom τ.positive
    (Bevel.index_caps H).1 le_rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (bdr:=r) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF hr
  obtain ⟨table⟩ := g.table
  exact rejectB hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ h₀ hroof p.toBasics (hs n hn) τ.short he
    (fun z hz i j h₁ h₂ => τ.further hh hu hμ hφ hallow hy hz h₁ h₂)

theorem Trace.haltRegion {Q : ℕ} (τ : Trace ρ fam D S) (g : Inlet ρ fam R E)
    (hh : PrimeCase fam jets R H) (hu : Raw.index H ≤ 12)
    (hp : RegionPlan H.totalDegree (Raw.index H) Q i j)
    (hw : Banner.width (toE H) ≤ Q)
    (hi : i ≤ altitude (131071+D.natDegree) H)
    (hj : altitude (131071+D.natDegree) H < j) : False := by
  have ⟨hlo,hhi⟩ := slope_range H
  exact τ.haltRegionSlope g hh hu hp hw hi hj (Nat.zero_le _) (by omega)

end Aster71.Swell
end
end
