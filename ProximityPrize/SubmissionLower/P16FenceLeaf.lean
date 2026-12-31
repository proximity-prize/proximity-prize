import ProximityPrize.SubmissionLower.P17LeadQuickGroup
import ProximityPrize.SubmissionLower.P17LeadBoundGroup
set_option autoImplicit false
set_option linter.all false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 32000
set_option backward.isDefEq.respectTransparency false
noncomputable section

namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ r₀ L : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)


open Swell Biv
variable {L₀ L₁ t₀ δ localY₀ localY₁ X₀ : ℕ}

variable {i' g₂ g g₀ g₁ : ℕ}

def leafMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀ ∧ p≤w ∧ r₀≤u ∧ L₀≤a+w ∧ z≤w ∧ t₀≤u) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  hotTest (a-b) (w-u) (z-t₀) (w-u) m &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  Tests.check (fun j =>
    if 3*w≤2*(m-e*j)+z ∧ 3*(w-u)≤2*(m-e*j-j)+(z-t₀) ∧ 4*w≤3*(m-e*j) ∧ 4*(w-u)≤3*(m-e*j-j) then
      rillOrder b u a w z w (a+w-L₀) t₀ u L₁ (m-e*j) j δ
    else rillOrder b u a w w w (a+w-L₀) u u L₁ (m-e*j) j δ) (b+u+1)



theorem leafMeter_sound (h : leafMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    FlexMeter b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  simp only [leafMeter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hw,hz,hp,hL,hp',hr,hhi,hzw,htu⟩,ht⟩,ht'⟩,htw⟩,hs⟩ := h
  refine ⟨ha,hw,hz,hp,hL,fun j hj => ?_⟩
  have he := Tests.checked hs (Nat.lt_succ_of_le hj)
  split at he
  · simp only [rillOrder,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (a-b-(m-e*j))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht'
    refine ⟨a+w-v,w,u,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    exact rebate_sound hy (fit_sound hi) (fit_sound hj) hb
  simp only [rillOrder,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
  let v := min (a+w-L₀) (a-b-(m-e*j))
  have hl : v ≤ a+w-L₀ := min_le_left ..
  have hx : b+u≤v+L₁ := hv
  obtain ⟨n,hn,hh⟩ := hotTest_sound htw
  refine ⟨a+w-v,w,u,w,u,hzw,htu,hw,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
  rw [flex_diff ha hw hx]
  exact rebate_sound hy (fit_sound hi) (fit_sound hj) hb
def Ticket.leafCheck (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g₁
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁ ∧ (g₀=g₁ ∨ a-b+(w-u)≤L₀-L₁)) &&
  ready a w z q₀ L₀ && ready (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) &&
  decide (d≤e ∧ (i=131071*b ∨ 132140*b≤ i) ∧ max i (132140*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132140*b)) 1069 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1069 &&
    leafMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.leafSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.leafCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1069) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsBF b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [leafCheck,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ht,hA⟩,hB⟩,he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  obtain ⟨hL,hL₀,hL₁,hg₁⟩ := ht
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  exact ⟨a+w-localY₀,b+g₁,m,e,δ,Nat.add_le_add_left hg' _,hg₁.imp_left
    (fun h => congrArg (b+·) (by omega : g=g₁)),he,allowed_down ha hr hh,
    leafMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def leafPack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.leafCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      leafPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem leafAgree {xs : List Ticket}
    (hx : leafPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [leafPack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [leafPack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.leafSound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk

end Pine71.Bevel
end
noncomputable section
section
namespace Pine71.Bevel
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}

open Banner
variable {P S U : Labels k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {δ : ℕ}
  {π : Labels k →ₗ[k] Labels k}
local notation "LC" => Polynomial.C (R:=Form k)
local notation "LV" => (Polynomial.X : Labels k)
variable {E : Type} [Field E] [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
local notation "ν" => algebraMap (Polynomial k) E
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "CE" => MvPolynomial.C (σ:=Coord) (R:=E)
local notation "XE" => MvPolynomial.X (σ:=Coord) (R:=E)

open Census Koala73.Geometry Koala73.Loom
variable {L : Type} [Field L] [Algebra E L] {φ : MvPolynomial Coord E →ₐ[E] L}

variable {rd : ℕ → ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Ladder


theorem interpolateLeadLeaf (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ i∈range (l+1),∑ t ∈ range (w+1),
      Clipped.incrementR t₀ a w z H.totalDegree (Raw.index H) (width (toE H)) t*rd i t ≤ (l+1)*c) :
    ∃ i≤l,∃ t≤w,∃ U : Submodule E (Polynomial L),U ≤ Banner.palette l (Clipped.tailViewC φ a w z (w+1)) ∧
      (U ≤ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (rd i t)) ∧ ¬deduction (Clipped.tailViewC φ a w z (t+1)) (Clipped.tailViewC φ a w z (w+1)) U i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.view_incrementR hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨i,hi,t,hw,hy⟩ := sieveLead (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.view_startC φ a w z) (Clipped.view_monoC φ a w z)
    (fun _ => Clipped.view_finiteC) (fun t _ => (hr t).1)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨i,hi,t,hw,_,?_,?_,hy⟩
  · apply Submodule.span_le.mpr
    rintro _ ⟨P,hP,rfl⟩
    exact Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP.1))
  refine Submodule.span_mono (Set.image_mono ?_)
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel
end

end
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 16000
set_option linter.all false
noncomputable section

namespace Pine71.Swell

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

variable {z₀ f i' : ℕ}
theorem ClosedAt.leafFlex (page : LeafCard b u r v a w z₀ l d c)
    (hx : Bevel.CoverF b u a w z₀ w r u l d c i j 0 u) (hmax : q≤v) :
    ClosedAt b u r f q i j := by
  intro k _ _ fam ρ R H D S E _ _ _ _ _ τ g hh hu h₅ hb hi ht hf hq lo he
  subst b u r f q
  let d' := 131071+D.natDegree
  have hw := (Banner.width_bound (MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E) H)).trans hh.full.index.le
  have hm := Plane.partial_width hh.full.derivative
  have hd' := altitude_degree d' hh.prime.ne_zero
  have ⟨hs,ht⟩ := slope_range H
  have hfund := hx D.natDegree (altitude d' H) (topSlope H-H.totalDegree) τ.short hd' lo he (Nat.zero_le _) (by omega)
  rw [FundsBF,Nat.add_sub_of_le hs] at hfund
  obtain ⟨L₀,L₁,m,e,δ,hS,hS',he',hallow,hF⟩ := hfund
  obtain ⟨L,hL',hAL,φ,hφ,hf⟩ := field hh.full.prime
  choose μ hμ using fun i => precision_exists hh.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨table⟩ := g.table
  obtain ⟨rd,hcost,hs⟩ := page.tab _ hm (le_min hw hmax)
  obtain ⟨i,hi,n,hn,U,hcover,hU,had⟩ := Bevel.interpolateLeadLeaf hh.toAtom τ.positive
    rfl (Bevel.index_caps H).2 le_rfl hS hS'
    (rd:=rd) (π:=S.swap l) (fun P hv => Bevel.stable_axis S P hv) hμ IRSProfile.card_index hφ hF
    hcost
  obtain ⟨l',hi',bas,hmix⟩ := hs i (Nat.lt_succ_of_le hi)
  exact had (leadShade hh.full table hh.large hh.band (hh.toAtom.short g.seed) hh.mixed hφ hf
    ρ hcover (Clipped.view_monoC φ _ _ _ (Nat.succ_le_succ hn))
    (Clipped.widen_roof φ) (fun _ => Clipped.widen_roof φ)
    hi' hn page.big bas (hmix n hn) τ.short he'
    (fun _ hy z hz i j h₁ h₂ => τ.further hh (hu.trans (by decide)) hμ hφ hallow (hU hy) hz h₁ h₂))


end Pine71.Swell
end
