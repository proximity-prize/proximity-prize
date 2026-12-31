import ProximityPrize.SubmissionLower.P16Arc037
import ProximityPrize.SubmissionLower.P16CliffWindow
import ProximityPrize.SubmissionLower.P16BevelRank
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16Arc029
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16Slateord6_19
import ProximityPrize.SubmissionLower.P16BevelTangent

section PartP16Slateord9_17
section PackP16RillMeter
set_option linter.all false
set_option Elab.async false

section UnitRillMeter
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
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

variable {g g₀ g₁ : ℕ}

def rillOrder (b u a w z p y t r L m j δ : ℕ) :=
  let v := min y (a-b-m)
  let x := v+L-(b+u)
  decide (b+u ≤ v+L ∧ x≤v) &&
  checksFit a w z p v m && checksFit (a-b) (w-u) (z-t) (p-r) x (m-j) &&
  rebateTest b u a w z p t r v x m j δ

def rillMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  if a+w ≤ L₀ then meterTestB b u a w z p L₀ t₀ r₀ L₁ m e δ else
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  Tests.check (fun j => rillOrder b u a w z p (a+w-L₀) t₀ r₀ L₁ (m-e*j) j δ) (b+u+1)

theorem rillMeter_sound (h : rillMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    MeterC b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  unfold rillMeter at h
  split at h
  · exact meter_soundB h
  rename_i h₀
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hw,hz,hp,hL⟩,ht⟩,hs⟩ := h
  refine ⟨ha,hw,hz,hp,hL,hotTest_sound ht,fun j hj => ?_⟩
  have he := Tests.checked hs (Nat.lt_succ_of_le hj)
  simp only [rillOrder,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
  let v := min (a+w-L₀) (a-b-(m-e*j))
  have hl : v ≤ a+w-L₀ := min_le_left ..
  have hx : b+u≤v+L₁ := hv
  refine ⟨a+w-v,by omega,?_⟩
  rw [Nat.succ_mul,←Nat.sub_sub,show a+w-v-L₁=a-b+(w-u)-(v+L₁-(b+u)) by omega]
  exact rebate_sound hy (fit_sound hi) (fit_sound hj) hb

def Ticket.rillCheck (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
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
    rillMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.rillSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.rillCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1069) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsB b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [rillCheck,Bool.and_eq_true,decide_eq_true_eq] at hx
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
    rillMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def rillPack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.rillCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      rillPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem rillAgree {xs : List Ticket}
    (hx : rillPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    Coverage b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [rillPack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [rillPack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.rillSound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk


end Pine71.Bevel
end
end UnitRillMeter

section UnitBrookFlex
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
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

variable {g g₀ g₁ : ℕ}


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
structure FlexMeter (b u a w z q₀ L₀ t₀ r₀ L₁ m e δ : ℕ) : Prop where
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀
  localFee : ∀ j ≤ b+u, ∃ U P R z₂ t₂, z≤z₂ ∧ t₀≤t₂ ∧ t₂≤z₂ ∧ L₀≤U ∧ q₀≤P ∧ r₀≤R ∧ R≤P ∧
    (∃ n,m-e*j-j ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z₂-t₂) (P-R) n) ∧
    bill a w z₂ P U (m-e*j) ≤ δ + bill (a-b) (w-u) (z₂-t₂) (P-R) (U-L₁) (m-e*j-j)

theorem FlexMeter.fee [CharP k 2130706433] (h : FlexMeter H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    ∃ B s C, finrank k ((stock k a w z q₀ L₀ d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) C s B (m-e*j))) ≤ δ := by
  obtain ⟨U,P,W,z₂,t₂,hz,ht',hT,hu,hp',hr,hs,⟨t,ht,hb⟩,hl⟩ := h.localFee j (contact_bound hH hp.divides)
  have he : stock k a w z q₀ L₀ d n ≤ frame k a w z₂ P U := by
    intro F hF
    obtain ⟨ha,hw,hz',hq,hl⟩ := joint_box.mp (stock_le hF)
    exact joint_box.mpr ⟨ha,hw,hz'.trans hz,hq.trans hp',hl.trans hu⟩
  have hw : H ∈ frame k H.totalDegree (Raw.index H) t₂ W L₁ := by
    obtain ⟨ha,hw,hz,hq,hl⟩ := joint_box.mp hh
    exact joint_box.mpr ⟨ha,hw,hz.trans ht',hq.trans hr,hl⟩
  refine ⟨U-L₁,P-W,z₂-t₂,?_⟩
  have hx := modTest_boundC (H:=H) hw h.size h.width hT hs (h.sloped.trans hu) hp hb ht
    (stock k a w z q₀ L₀ d n) he
  exact Nat.le_of_add_le_add_right (hx.trans hl)

variable [Fintype ι]
theorem reserve_boundFlex [CharP k 2130706433] (h : FlexMeter H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) := by
  choose B W C hB using fun i => h.fee hh hH (hp i) d n
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (C i) (W i) (B i) (m-e*μ i)
  let t₂ (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (C i) (W i) (B i) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (t₂ i) := fun i => by unfold t₂;infer_instance
  let _ : ∀ i,Module k (t₂ i) := fun i => by unfold t₂;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => m-e*μ i) H a w z q₀ L₀ d n) (P:=t₂) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  rw [←hc,←card_univ,←smul_eq_mul,←sum_const]
  exact sum_le_sum fun i _ => hB i

def flexMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀ ∧ p≤w ∧ r₀≤u ∧ L₀≤a+w ∧ z≤w ∧ t₀≤u) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  hotTest (a-b) (w-u) (z-t₀) (w-u) m &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  Tests.check (fun j =>
    if 3*w≤2*(m-e*j) ∧ 3*(w-u)≤2*(m-e*j-j) then
      brookOrder b u a w z p (a+w-L₀) t₀ r₀ L₁ (m-e*j) j δ
    else if 3*w≤2*(m-e*j)+z ∧ 3*(w-u)≤2*(m-e*j-j)+(z-t₀) ∧ 4*w≤3*(m-e*j) ∧ 4*(w-u)≤3*(m-e*j-j) then
      rillOrder b u a w z w (a+w-L₀) t₀ u L₁ (m-e*j) j δ
    else rillOrder b u a w w w (a+w-L₀) u u L₁ (m-e*j) j δ) (b+u+1)

theorem flex_le (h : L₀ ≤ a+w) (hl : v ≤ a+w-L₀) : L₀≤a+w-v := by omega
theorem flex_diff (ha : b≤a) (hw : u≤w) (hx : b+u≤v+L₁) :
    a+w-v-L₁=a-b+(w-u)-(v+L₁-(b+u)) := by omega

theorem flexMeter_sound (h : flexMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    FlexMeter b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  simp only [flexMeter,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hw,hz,hp,hL,hp',hr,hhi,hzw,htu⟩,ht⟩,ht'⟩,htw⟩,hs⟩ := h
  refine ⟨ha,hw,hz,hp,hL,fun j hj => ?_⟩
  have he := Tests.checked hs (Nat.lt_succ_of_le hj)
  split at he
  · simp only [brookOrder,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (min (a-b-(m-e*j)) (min ((a+4*p-(m-e*j)-w)/3) ((a-b+4*(p-r₀)-(m-e*j-j)-(w-u))/3)))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht
    refine ⟨a+w-v,p,r₀,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,le_rfl,le_rfl,hp,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    exact brookRebate_sound hy (fit_sound hi) (fit_sound hj) hb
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
end Pine71.Bevel
end
end UnitBrookFlex

section UnitWindVault
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace Pine71.Bevel
variable {χ : Vault} {ξ : ℕ}
open Pine71.Contact Koala73.Geometry.HalyardP16 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open Layers Raw Census
open scoped Classical Pointwise
local notation "Coord" => Fin 4

variable {k : Type} [Field k] {a b c d e f h i j l m n p q r s t u v w z q₀ L₀ t₀ r₀ L₁ : ℕ}
  {F G H Q R : Form k} {x y : Shape} {α β : k}
local notation "cc" => MvPolynomial.C (σ:=Coord) (R:=Polynomial k)
local notation "xx" => MvPolynomial.X (R:=Polynomial k) (σ:=Coord)



variable {L₀ L₁ t₀ : ℕ}
variable {ι : Type} {pin msg : ι → k}

variable {μ : ι → ℕ}

structure WindSlide (χ : Vault) (ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h : ℕ) : Prop where
  limit : 5*ξ≤e
  size : b ≤ a
  width : u ≤ w
  cap : t₀ ≤ z
  joint : r₀≤q₀
  sloped : L₁≤L₀

  localFee : ∀ j ≤ b+u, ∃ U P R z₂ t₂, z≤z₂ ∧ t₀≤t₂ ∧ t₂≤z₂ ∧ L₀≤U ∧ q₀≤P ∧ r₀≤R ∧ R≤P ∧
    (∃ n,payAt m e ξ j-j ≤ n ∧ DoubleCut.BalancedC (a-b) (w-u) (z₂-t₂) (P-R) n) ∧
    bill a w z₂ P U (payAt m e ξ j) + χ.wage*squareAt χ.order j ≤ δ+χ.refund + bill (a-b) (w-u) (z₂-t₂) (P-R) (U-L₁) (payAt m e ξ j-j)

variable {δ L Ht : ℕ}
theorem WindSlide.fee [CharP k 2130706433] (h : WindSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Atom R H) (hp : Precision α β H j) (d n : ℕ) :
    ∃ B s C, finrank k ((stock k a w z q₀ L₀ d n).map
      (modTestC H α β (a-H.totalDegree) (w-Raw.index H) C s B (payAt m e ξ j))) + χ.wage*squareAt χ.order j ≤ δ+χ.refund := by
  obtain ⟨U,P,W,z₂,t₂,hz,ht',hT,hu,hp',hr,hs,⟨t,ht,hb⟩,hl⟩ := h.localFee j (contact_bound hH hp.divides)
  have he : stock k a w z q₀ L₀ d n ≤ frame k a w z₂ P U := by
    intro F hF
    obtain ⟨ha,hw,hz',hq,hl⟩ := joint_box.mp (stock_le hF)
    exact joint_box.mpr ⟨ha,hw,hz'.trans hz,hq.trans hp',hl.trans hu⟩
  have hw : H ∈ frame k H.totalDegree (Raw.index H) t₂ W L₁ := by
    obtain ⟨ha,hw,hz,hq,hl⟩ := joint_box.mp hh
    exact joint_box.mpr ⟨ha,hw,hz.trans ht',hq.trans hr,hl⟩
  refine ⟨U-L₁,P-W,z₂-t₂,?_⟩
  have hx := modTest_boundC (H:=H) hw h.size h.width hT hs (h.sloped.trans hu) hp hb ht
    (stock k a w z q₀ L₀ d n) he
  omega

variable [Fintype ι]
theorem reserve_wind [CharP k 2130706433] (h : WindSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ L Ht)
    (bal : χ.total μ)
    (hh : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁) (hH : Raw.Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    volume a w z q₀ L₀ d n ≤ 262144*δ+finrank k (reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) := by
  choose B W C hB using fun i => h.fee hh hH (hp i) d n
  let f (i : ι) := modTestC H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (C i) (W i) (B i) (payAt m e ξ (μ i))
  let t₂ (i : ι) := Image (pin i) (payAt m e ξ (μ i)) ⧸ shadowC H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (C i) (W i) (B i) (payAt m e ξ (μ i))
  let _ : ∀ i,AddCommGroup (t₂ i) := fun i => by unfold t₂;infer_instance
  let _ : ∀ i,Module k (t₂ i) := fun i => by unfold t₂;infer_instance
  have ht := simultaneous (V:=stock k a w z q₀ L₀ d n)
    (W:=reserveC pin msg (fun i => payAt m e ξ (μ i)) H a w z q₀ L₀ d n) (P:=t₂) f (by
      intro F hF hh
      refine in_reserveC.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zeroC.mp (hh i)
      exact ⟨G,hg⟩)
  rw [stock_dim] at ht
  refine ht.trans (Nat.add_le_add_right ?_ _)
  have hsum := sum_le_sum (s:=univ) (fun i _ => hB i)
  rw [sum_add_distrib,←mul_sum,sum_const,card_univ,hc,smul_eq_mul,mul_add] at hsum
  unfold Vault.total at bal
  have bound := bal
  exact Nat.le_of_add_le_add_right ((Nat.add_le_add_left bound _).trans hsum)

end Pine71.Bevel
end
noncomputable section
namespace Pine71.Bevel
variable {χ : Vault} {ξ : ℕ}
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
variable [Fintype ι] [CharP k 2130706433]

theorem archive_wind (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : WindSlide χ ξ H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ (altitude (131071+D.natDegree) H) D.natDegree)
    (bal : χ.total μ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => payAt m e ξ (μ i)) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_wind hM bal ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => payAt m e ξ (μ i))
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg



end Pine71.Bevel
end
noncomputable section
namespace Pine71.Bevel
variable {χ : Vault} {ξ : ℕ}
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

variable {bdr : ℕ → ℕ}


structure WindPlan (χ : Vault) (ξ b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : WindSlide χ ξ b u a w z q₀ L₀ t₀ r₀ L₁ m e δ L h
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

variable [Fintype ι] [CharP k 2130706433]

end Pine71.Bevel
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Pine71.SlopeTrim

open Pine71.Contact Pine71.Bevel Pine71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.PinePivot16
open scoped Classical Pointwise
local notation "Coord" => Fin 4
variable {k : Type} [Field k] {a w z q₀ l L₀ L₁ Lmax : ℕ}
variable {E L : Type} [Field E] [Field L] [Algebra E L]
  [Algebra (Polynomial k) E] [IsFractionRing (Polynomial k) E]
  {φ : MvPolynomial Coord E →ₐ[E] L} {P : Labels k} {ω : Coord → ℕ}
local notation "toE" => MvPolynomial.map (σ:=Coord) (algebraMap (Polynomial k) E)
local notation "AB" => FrameBounds.mk a w z q₀ Lmax

variable {F H R : Form k} {D : Polynomial k} {ι : Type}
  {pin msg : ι → k} {μ : ι → ℕ} {π : Labels k →ₗ[k] Labels k}
  {χ : Vault} {ξ t₀ r₀ m e δ c : ℕ} {bdr : ℕ → ℕ}
variable [Fintype ι] [CharP k 2130706433]

theorem weighted_wind (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H ≤ t₀) (hz₀ : Clipped.endWeight H=t₀ ∨ w-Raw.index H≤z-t₀) (hQ : topPair H≤r₀)
    (hp₀ : topPair H=r₀ ∨ w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H=L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hL : L₀≤Lmax) (hω : ∀ x : Shape,Finsupp.weight ω x≤ord x)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (bal : χ.total μ)
    (hφ : principal φ (toE H))
    (hM : WindPlan χ ξ H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l AB ω (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_wind hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FrameBounds.allows AB (toE H) := by
    unfold FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,base_pair,base_slope]
    exact ⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hS.trans (hM.meter.sloped.trans hL)⟩
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) hz₀ hp₀ hs store_le
    (roof_start φ l AB ω) (roof_mono φ l AB ω)
    (fun _ => roof_finite) (fun t _ => hr t)
    (fun P hP => project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.SlopeTrim
end
end UnitWindVault

section UnitWindRoute
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Bevel
open Contact Swell Biv Spire.Third.Cliff
open Finset
variable {a b c d e h i j k l m n p q r s t u v w y z R B G Z₀ L M C δ : ℕ}

variable {L₀ L₁ t₀ r₀ g σ : ℕ} {T : Pay}

def wingCheck (b u a w z p L₀ t₀ r₀ L₁ m e δ M B C : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀ ∧ p≤w ∧ r₀≤u ∧ L₀≤a+w ∧ z≤w ∧ t₀≤u) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  hotTest (a-b) (w-u) (z-t₀) (w-u) m &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  Tests.check (fun j =>
    decide (B*squareAt M j≤δ+C) &&
    if 3*w≤2*(m-e*j) ∧ 3*(w-u)≤2*(m-e*j-j) then
      brookOrder b u a w z p (a+w-L₀) t₀ r₀ L₁ (m-e*j) j (δ+C-B*squareAt M j)
    else if 3*w≤2*(m-e*j)+z ∧ 3*(w-u)≤2*(m-e*j-j)+(z-t₀) ∧ 4*w≤3*(m-e*j) ∧ 4*(w-u)≤3*(m-e*j-j) then
      rillOrder b u a w z w (a+w-L₀) t₀ u L₁ (m-e*j) j (δ+C-B*squareAt M j)
    else rillOrder b u a w w w (a+w-L₀) u u L₁ (m-e*j) j (δ+C-B*squareAt M j)) (b+u+1)

theorem wingCheck_sound {J : ℕ}
    (h : wingCheck b u a w z p L₀ t₀ r₀ L₁ m e (δ+J*σ) M B C=true)
    (Z₀ L h₀ : ℕ) :
    WindSlide (grantVault M B (C+(J-L)*σ) Z₀ h₀) 0 b u a w z p L₀ t₀ r₀ L₁ m e
      (δ+(1069-h₀)*Z₀+L*σ) L h₀ := by
  simp only [wingCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨ha,hw,hz,hp,hL,hp',hr,hhi,hzw,htu⟩,ht⟩,ht'⟩,htw⟩,hs⟩ := h
  refine ⟨by simp,ha,hw,hz,hp,hL,fun j hj => ?_⟩
  have he := Tests.checked hs (Nat.lt_succ_of_le hj)
  rw [Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨hB,he⟩ := he
  simp only [payAt,Sprig.supplement,mul_zero,zero_mul,add_zero,Nat.sub_zero,grantVault,Nat.sub_mul J L σ]
  split at he
  · simp only [brookOrder,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (min (a-b-(m-e*j)) (min ((a+4*p-(m-e*j)-w)/3) ((a-b+4*(p-r₀)-(m-e*j-j)-(w-u))/3)))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht
    refine ⟨a+w-v,p,r₀,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,le_rfl,le_rfl,hp,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    dsimp only [v]
    have hh₁ := brookRebate_sound hy (fit_sound hi) (fit_sound hj) hb
    omega
  split at he
  · simp only [rillOrder,Bool.and_eq_true,decide_eq_true_eq] at he
    obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
    let v := min (a+w-L₀) (a-b-(m-e*j))
    have hl : v ≤ a+w-L₀ := min_le_left ..
    have hx : b+u≤v+L₁ := hv
    obtain ⟨n,hn,hh⟩ := hotTest_sound ht'
    refine ⟨a+w-v,w,u,z,t₀,le_rfl,le_rfl,hz,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
    rw [flex_diff ha hw hx]
    dsimp only [v]
    have hh₁ := rebate_sound hy (fit_sound hi) (fit_sound hj) hb
    omega
  simp only [rillOrder,Bool.and_eq_true,decide_eq_true_eq] at he
  obtain ⟨⟨⟨⟨hv,hy⟩,hi⟩,hj⟩,hb⟩ := he
  let v := min (a+w-L₀) (a-b-(m-e*j))
  have hl : v ≤ a+w-L₀ := min_le_left ..
  have hx : b+u≤v+L₁ := hv
  obtain ⟨n,hn,hh⟩ := hotTest_sound htw
  refine ⟨a+w-v,w,u,w,u,hzw,htu,hw,flex_le hhi hl,hp',hr,hw,⟨n,le_trans (Nat.sub_le ..) ((Nat.sub_le ..).trans hn),hh⟩,?_⟩
  rw [flex_diff ha hw hx]
  dsimp only [v]
  have hh₁ := rebate_sound hy (fit_sound hi) (fit_sound hj) hb
  omega

def Window.wing (x : Window) (T : Pay) (b u g a w z p t r l d c σ : ℕ) :=
  let L₀ := a+w-x.trim
  let L₁ := b+g
  let edge := cornerB b u a w z p L₀ t r L₁ l x.level x.stride
  x.stream T b a d σ &&
  decide (a≤l ∧ a≤L₀ ∧ a-b≤L₀-L₁) &&
  ready a w z p L₀ && ready (a-b) (w-u) (z-t) (p-r) (L₀-L₁) &&
  edge (x.bound 0+x.lower*σ) c x.lower 0 && edge (x.charge+max x.lower (132140*b)*σ) c (max x.lower (132140*b)) 1069 &&
  edge (x.bound 0+x.upper*σ) c x.upper 0 && edge (x.charge+x.upper*σ) c x.upper 1069 &&
  wingCheck b u a w z p L₀ t r L₁ x.level x.stride (x.charge+x.upper*σ) x.order x.wage x.rebate

theorem Window.wing_sound {x : Window}
    (hx : x.wing T b u g a w z p t r l d c σ=true)
    (hh : h≤1069) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
    x.stream T b a d σ=true ∧ d≤x.stride ∧ allowed (131071+h) L x.level x.stride ∧
    WindPlan (x.pledge σ L h) 0 b u L h l a w z p (a+w-x.trim) t r (b+g)
      x.level x.stride (x.bound h+L*σ) c := by
  simp only [wing,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨hx,hL,hL₀,hL₁⟩,hA⟩,hB⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  refine ⟨hx,?_⟩
  simp only [stream,decide_eq_true_eq] at hx
  obtain ⟨he,hi,hj,hk,_⟩ := hx
  have ha : allowed 131071 x.upper x.level x.stride := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L x.level x.stride := by
    have hv := Nat.mul_le_mul_left x.stride (show L+178305-(131071+h)≤x.upper+178305-131071 by omega)
    unfold limitAt
    omega
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132140*b≤x.lower := by omega
  have hleft := corner_soundB hM hN hF hG h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,wingCheck_sound (J:=x.upper) (σ:=σ) (δ:=x.charge) hm x.decay L h,hL,hL₀,hL₁,hw,
    Tilt.glide_from (N:=0) (σ:=σ) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩


end Pine71.Bevel
end
end UnitWindRoute

section UnitGroveWalk
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
namespace Pine71.Spire.Third.Cliff
open Pine71.Bevel
variable {T : Pay} {b u g a w z p r f l d c i j k : ℕ} {wide : Bool}
structure Slip where
  win : Bevel.Window
  slope : ℕ

def Slip.test (s : Slip) (T : Pay) (b u g a w z p r f l d c : ℕ) :=
  if r=1 then s.win.wing T b u g a w z p 1 f l d c s.slope
  else s.win.swing T b u g a w z p (2*z) f l d c s.slope

def walk (T : Pay) (b u g a w z p r f l d c : ℕ) (wide : Bool) (j : ℕ) : ℕ → List Slip → Bool
  | i, [] => decide (j ≤ i)
  | i, s::ss => decide (s.win.lower=i) && (!wide || decide (s.win.trim=0)) &&
    s.test T b u g a w z p r f l d c && walk T b u g a w z p r f l d c wide j (s.win.upper+1) ss

def Row (T : Pay) (b u g a w z p r f l d c : ℕ) (wide : Bool) (i j : ℕ) : Prop :=
  ∀ L, i≤L → L<j → ∃ s : Slip, s.win.lower≤L ∧ L≤s.win.upper ∧
    (wide=true → s.win.trim=0) ∧ s.test T b u g a w z p r f l d c = true

theorem onRow {ss : List Slip} (hx : walk T b u g a w z p r f l d c wide j i ss=true) :
    Row T b u g a w z p r f l d c wide i j := by
  intro L hl hr
  induction ss generalizing i with
  | nil => simp only [walk,decide_eq_true_eq] at hx; omega
  | cons s ss ih =>
    simp only [walk,Bool.and_eq_true,decide_eq_true_eq] at hx
    by_cases h : L≤s.win.upper
    · refine ⟨s,by omega,h,fun he => ?_,hx.1.2⟩
      simpa [he] using hx.1.1.2
    exact ih hx.2 (by omega)

theorem Row.join (h : Row T b u g a w z p r f l d c wide i k)
    (h' : Row T b u g a w z p r f l d c wide k j) :
    Row T b u g a w z p r f l d c wide i j := by
  intro L hl hr
  exact if e : L<k then h L hl e else h' L (by omega) hr

def Grove (T : Pay) (b u a w z p r f l d c i j : ℕ) : Prop :=
  ∀ g, g≤u → ∀ L, i≤L → L<j → ∃ (g₀ : ℕ) (s : Slip), s.win.lower≤L ∧ L≤s.win.upper ∧
    (g=g₀ ∨ g₀=u ∧ s.win.trim=0) ∧ s.test T b u g₀ a w z p r f l d c=true

theorem Row.all (h : Row T b u u a w z p r f l d c true i j) :
    Grove T b u a w z p r f l d c i j := by
  intro g _ L hl hr
  obtain ⟨s,x,y,e,t⟩ := h L hl hr
  exact ⟨u,s,x,y,Or.inr ⟨rfl,e rfl⟩,t⟩

theorem Grove.rows (h : ∀ g, g≤u → Row T b u g a w z p r f l d c false i j) :
    Grove T b u a w z p r f l d c i j := by
  intro g hg L hl hr
  obtain ⟨s,x,y,_,t⟩ := h g hg L hl hr
  exact ⟨g,s,x,y,Or.inl rfl,t⟩
end Pine71.Spire.Third.Cliff
end UnitGroveWalk

section UnitBrookReady
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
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

structure FundedF (b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c : ℕ) : Prop where
  meter : FlexMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ
  labels : a≤l
  root : a≤L₀
  rest : a-b≤L₀-L₁
  whole : L+131071*(a-b)≤limitAt (131071+h) L m e
  extra : debitC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) h δ c <
    creditC l a w z q₀ L₀ t₀ r₀ L₁ b u (limitAt (131071+h) L m e) L h

def FundsBF (b u a w z q₀ t₀ r₀ l d c g L h : ℕ) :=
  ∃ L₀ L₁ m e δ,b+g≤L₁ ∧ (b+g=L₁ ∨ a-b+(w-u)≤L₀-L₁) ∧ d≤e ∧
    allowed (131071+h) L m e ∧ FundedF b u L h l a w z q₀ L₀ t₀ r₀ L₁ m e δ c

def CoverF (b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ : ℕ) :=
  ∀ h L g,h≤1069 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
    FundsBF b u a w z q₀ t₀ r₀ l d c g L h

def Ticket.brookCheck (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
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
    flexMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.brookSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.brookCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1069) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsBF b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [brookCheck,Bool.and_eq_true,decide_eq_true_eq] at hx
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
    flexMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def brookPack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.brookCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      brookPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem brookAgree {xs : List Ticket}
    (hx : brookPack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [brookPack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [brookPack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.brookSound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk


theorem CoverF.join (h₀ : CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : CoverF b u a w z q₀ t₀ r₀ l d c j i' g₀ g₁) :
    CoverF b u a w z q₀ t₀ r₀ l d c i i' g₀ g₁ := by
  intro h L g hh hd hl hr hg hk
  rcases lt_or_ge L j with he|he
  · exact h₀ h L g hh hd hl he hg hk
  exact h₁ h L g hh hd he hr hg hk

theorem CoverF.stack (h₀ : CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁)
    (h₁ : CoverF b u a w z q₀ t₀ r₀ l d c i j (g₁+1) g₂) :
    CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₂ := by
  intro h L g hh hd hl hr hg hk
  rcases le_or_gt g g₁ with he|he
  · exact h₀ h L g hh hd hl hr hg he
  exact h₁ h L g hh hd hl hr he hk

end Pine71.Bevel
end
end UnitBrookReady

section UnitBrookStore
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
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

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]

theorem archive_surplusFlex (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hl : a≤l) (hs₀ : a≤L₀) (hs₁ : a-H.totalDegree ≤ L₀-L₁)
    (ht : H ∈ frame k H.totalDegree (Raw.index H) t₀ r₀ L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hM : FlexMeter H.totalDegree (Raw.index H) a w z q₀ L₀ t₀ r₀ L₁ m e δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debitC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n D.natDegree δ c <
      creditC l a w z q₀ L₀ t₀ r₀ L₁ H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*volume (a-H.totalDegree) (w-Raw.index H) (z-t₀) (q₀-r₀) (L₀-L₁)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (store pin msg (fun i => m-e*μ i) H D π l a w z q₀ L₀ t₀ r₀ L₁ (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lowerC a w z q₀ L₀ (131071+h) (n+h*a)
  have h₂ := residual_columnsC hn (w-u) (z-t₀) (q₀-r₀) (L₀-L₁) h
  have h₃ := exact_rank hD (show a≤a from le_rfl) hl hs₀ w z q₀
  have h₄ := exact_rank hD (show a-b≤a from Nat.sub_le _ _) hl hs₁ (w-u) (z-t₀) (q₀-r₀)
  have h₅ := reserve_boundFlex hM ht hh hf hc (131071+h) (n+h*a)
  have h₆ := store_rank hh hD hM.size hM.width hM.cap hM.joint hM.sloped ht hp pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg


theorem interpolateFlex (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementBrook t₀ a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ DoubleCut.roofC φ l a w z q₀ r₀ (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementBrook hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => DoubleCut.roof_finiteC) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩


end Pine71.Bevel
end
end UnitBrookStore

section UnitShoreMeter
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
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

variable {g g₀ g₁ : ℕ}


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
def shoreMeter (b u a w z p L₀ t₀ r₀ L₁ m e δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ t₀≤z ∧ r₀≤p ∧ L₁≤L₀ ∧ p≤w ∧ r₀≤u ∧ L₀≤a+w ∧ z≤w ∧ t₀≤u) &&
  hotTest (a-b) (w-u) (z-t₀) (p-r₀) m &&
  hotTest (a-b) (w-u) (z-t₀) (w-u) m &&
  hotTest (a-b) (w-u) (w-u) (w-u) m &&
  Tests.check (fun j =>
    if 3*w≤2*(m-e*j)+z ∧ 3*(w-u)≤2*(m-e*j-j)+(z-t₀) ∧ 4*w≤3*(m-e*j) ∧ 4*(w-u)≤3*(m-e*j-j) then
      rillOrder b u a w z w (a+w-L₀) t₀ u L₁ (m-e*j) j δ
    else rillOrder b u a w w w (a+w-L₀) u u L₁ (m-e*j) j δ) (b+u+1)

theorem shoreMeter_sound (h : shoreMeter b u a w z p L₀ t₀ r₀ L₁ m e δ=true) :
    FlexMeter b u a w z p L₀ t₀ r₀ L₁ m e δ := by
  simp only [shoreMeter,Bool.and_eq_true,decide_eq_true_eq] at h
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
def Ticket.shoreCheck (b u a w z q₀ t₀ r₀ l d c g₀ g₁ i : ℕ) (x : Ticket) :=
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
    shoreMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.shoreSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.shoreCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1069) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
    FundsBF b u a w z q₀ t₀ r₀ l d c g L h := by
  rcases x with ⟨m,e,j,δ,localY₀⟩
  simp only [shoreCheck,Bool.and_eq_true,decide_eq_true_eq] at hx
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
    shoreMeter_sound hm,hL,hL₀,hL₁,hw,
    GoodB.trapezoid ha hi hj (corner_soundB hM hN hF hG h₀)
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂)
      (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩

def shorePack (b u a w z q₀ t₀ r₀ l d c g₀ g₁ j : ℕ) : ℕ → List Ticket → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.shoreCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i &&
      shorePack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j (x.top+1) xs

theorem shoreAgree {xs : List Ticket}
    (hx : shorePack b u a w z q₀ t₀ r₀ l d c g₀ g₁ j i xs=true) :
    CoverF b u a w z q₀ t₀ r₀ l d c i j g₀ g₁ := by
  induction xs generalizing i with
  | nil =>
    rw [shorePack,decide_eq_true_eq] at hx
    intro h L g hh hd hl hr hg hk
    omega
  | cons x xs ih =>
    rw [shorePack,Bool.and_eq_true] at hx
    intro h L g hh hd hl hr hg hk
    by_cases he : L≤x.top
    · exact x.shoreSound hg hk hx.1 hh hl he hd
    exact ih hx.2 h L g hh hd (by omega) hr hg hk



end Pine71.Bevel
end
end UnitShoreMeter

section UnitBrookStream
set_option autoImplicit false

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Pine71.Swell
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r v l e c t q i j x : ℕ} {xs : List Node}

structure StreamCard (b u r v a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,3≤q → q≤min u v → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (f t)

theorem streamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rillCheck a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive (le_min_iff.mp hu).1 ht hc'⟩⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)

end Pine71.Swell
end
end UnitBrookStream

end PackP16RillMeter

section PackP16TimberPrice
set_option linter.all false
set_option Elab.async false

section UnitTimberPrice
set_option autoImplicit false
set_option maxHeartbeats 2200000
noncomputable section
namespace Pine71.Swell.Timber
open Tests Layers Census Deck Gauge Pool
open Koala73.Geometry
variable {b u u₁ a w s l : ℕ} {B₁ : Box (Fin 4)}
def timberY (u : ℕ) := u-2
def timberX (b u : ℕ) := max (u-1) (b-1)
def timberRate (_b _u : ℕ) := 88280

def timberPrice (b u a w : ℕ) : ℚ :=
  let s := timberX b u
  let t := timberY u
  (timberRate b u:ℚ)^2 * Census.mixed s t b u a w

theorem Tile.timberPrice_eq (hx : Tile B₁ (timberX b u₁) (timberY u₁)) (a w : ℕ) :
    ticket B₁ 6 b u₁ ((timberRate b u₁:ℚ)^2) a w = timberPrice b u₁ a w := by
  unfold ticket Pine71.Layers.charge timberPrice
  rw [hx.x,hx.y]
  unfold Census.mixed
  push_cast
  ring

def timberGross (b u a w : ℕ) : ℕ :=
  let s := timberX b u
  let t := timberY u
  timberRate b u ^ 2 * t * ((6*u*a+6*w*b)*t+12*u*w*s-11*u*w*t)

def timberBill (b u a w : ℕ) : ℕ := (timberGross b u a w + 35999999)/36000000

def timberBillRate (b u : ℕ) := timberBill b u (b-1) (u-2)


theorem timberGross_identity (ht : timberY u₁≤timberX b u₁) (a w : ℕ) :
    (timberGross b u₁ a w:ℚ) = 36 * timberPrice b u₁ a w := by
  have he : 11*u₁*w*timberY u₁ ≤
      (6*u₁*a+6*w*b)*timberY u₁+12*u₁*w*timberX b u₁ := by
    refine (Nat.mul_le_mul_left _ ht).trans (le_add_left ?_)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide)))
  unfold timberGross timberPrice
  dsimp only
  rw [Nat.cast_mul,Nat.cast_sub he]
  unfold Census.mixed
  push_cast
  ring

theorem timberPrice_le (hp : core b u₁) (a w : ℕ) :
    timberPrice b u₁ a w ≤ 1000000*(timberBill b u₁ a w:ℚ) := by
  have he := timberGross_identity (show timberY u₁ ≤ timberX b u₁ by unfold timberY timberX; omega) a w
  have hh : (timberGross b u₁ a w:ℚ) ≤ 36000000*(timberBill b u₁ a w:ℚ) := by
    exact_mod_cast (show timberGross b u₁ a w ≤ 36000000*timberBill b u₁ a w by unfold timberBill;omega)
  linarith only [he,hh]

def timberBoth (b u a w l : ℕ) := 2*l*timberBill b u a w
def timberDrift (b u l : ℕ) := l*timberBillRate b u


end Pine71.Swell.Timber
end
end UnitTimberPrice

section UnitTimberOffer
-- TimberOffer

set_option autoImplicit false

section TimberOffer
section
/-! The two rational limits used at each pole node admit linear interpolation. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {θ x y z x' y' z' R R' : ℚ}


def budget (b u : ℕ) := Tests.income b u
def fuel (b u : ℕ) := budget b u/1000000 - (Tests.fee b u b u+719999999)/720000000 - 4

def cutTest (c m n t x y z r : ℕ) :=
  decide (1069*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1069) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1069*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1069*k<y
  cap : y≤1069*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1069*timberBoth b u a w l*47234) (k+1) (y-1069*k) y (y/1069)
  bend : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1069*timberBoth b u a w l*hazard u) (k+1) (y-1069*k) e (y/1069)

theorem Offer.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : Offer b u a w l e x y) (h₁ : Offer b u a w l e x' y') :
    Offer b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1069) (y'/1069)=blend θ y y'/1069 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1069*x) (y'-1069*x') = blend θ y y'-1069*blend θ x x' := by unfold blend;ring
  constructor
  · exact (blend.self θ 0).symm.le.trans (blend.mono h h' hx hx')
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hp hp' (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hY,hS,hD] at hr
  · have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hS,hD,blend.self] at hr

end Pine71.Swell.Timber
end
end

/- AsterCoastSlope71 -/
section
/-! Choose a slant with the required derivative and multiplicity costs. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {μ τ κ y : ℚ}

def nodeTest (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (1069*k<y ∧ y≤1069*l) &&
    cutTest (fuel b u) m n (1069*m*47234) (k+1) (y-1069*k) y y &&
    cutTest (fuel b u) m n (1069*m*hazard u) (k+1) (y-1069*k) e y

theorem node_sound (he : 0<e) (h : nodeTest b u a w l e k j=true) :
    Offer b u a w l e k j := by
  simp only [nodeTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,h₀⟩,h₁⟩ := h
  have hp := Nat.sub_pos_of_lt ha
  have hx := cut_sound (Nat.succ_pos k) hp ((Nat.zero_le _).trans_lt ha) ((Nat.zero_le _).trans_lt ha) h₀
  have hy := cut_sound (Nat.succ_pos k) hp he ((Nat.zero_le _).trans_lt ha) h₁
  rw [Nat.cast_succ,Nat.cast_sub ha.le,Nat.cast_mul,Nat.cast_ofNat] at hx hy
  exact ⟨Nat.cast_nonneg _,by exact_mod_cast ha,by exact_mod_cast hb,hx,hy⟩

def Slash (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*τ*(τ-k))<c

theorem slash (hp : 0<y) (he : 0<e)
    (hc : Cut c m n (1069*m*47234) (k+1:ℚ) (y-1069*k) y (y/1069))
    (hd : Cut c m n (1069*m*t) (k+1:ℚ) (y-1069*k) e (y/1069)) :
    Slash c m n k (1069/max 47234 ((t:ℚ)*y/e)) (y/1069) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1069-k=(y-1069*k)/1069 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1069*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1069*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1069=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1069/κ,y/1069,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slash hy he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]

end Pine71.Swell.Timber
end
end

/- AsterCoastToll71 -/
section
/-! A passing node leaves insufficient room for the regular sample count. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

open Tests
variable {μ τ : ℚ}

theorem Slash.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk : k<τ)
    (hh : Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ) :
    Deck.shared l k μ τ (timberPrice b u a w) (timberPrice b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*τ*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ ((Nat.cast_nonneg _).trans_lt hk)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*timberPrice b u a w ≤ 1000000*(timberBoth b u a w l:ℚ) := by
    unfold timberBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*timberPrice b u (b-1) (u-2) ≤ 1000000*x*(timberDrift b u l:ℚ) := by
    unfold timberDrift timberBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(timberBoth b u a w l:ℚ)+1000000*x*(timberDrift b u l:ℚ))/(x*τ) =
      1000000*((timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ+(timberBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def Suitable (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ Offer b u a w l e k y

end Pine71.Swell.Timber
end
end

noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}

variable {x y : ℕ} {xs : List Node}

theorem Offer.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : Offer b u a w l e i x) (h₁ : Offer b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      Offer b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ Offer.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Pine71.Swell.Timber
end
end TimberOffer

section TimberTurn
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {θ x y z x' y' z' R R' : ℚ}

-- In the second regime, split y / (2*k*(y-1069*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1069/2:ℚ)*t/(y*z))<c

theorem Turn.interpolate (h : 0≤θ) (h' : θ≤1)
    (hx : 0<x) (hx' : 0<x') (hy : 0<y) (hy' : 0<y') (hz : 0<z) (hz' : 0<z')
    (hR : 0<R) (hR' : 0<R')
    (h₀ : Turn c m n t x y z R) (h₁ : Turn c m n t x' y' z' R') :
    Turn c m n t (blend θ x x') (blend θ y y') (blend θ z z') (blend θ R R') := by
  have hP : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hT : blend θ (2*x) (2*x')=2*blend θ x x' := by unfold blend;ring
  have hm := fraction h h' (show 0<x+1 by positivity) (show 0<x'+1 by positivity)
    hR hR' (Nat.cast_nonneg m)
  have hn := fraction h h' hR hR' zero_lt_one zero_lt_one (Nat.cast_nonneg n)
  rw [blend.self,mul_one,mul_one,mul_one] at hn
  have ht := fraction h h' (show 0<2*x by positivity) (show 0<2*x' by positivity)
    hz hz' (Nat.cast_nonneg t)
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1069/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1069*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1069*i) (2*i*e) j=true) :
    Turn c m n t i (j-1069*i) e (j/1069) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1069:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1069*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1069*k<y
  cap : y≤1069*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1069*timberBoth b u a w l*47234) (k+1) (y-1069*k) (2138*k) (y/1069)
  bend : Turn (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (timberBoth b u a w l*hazard u) k (y-1069*k) e (y/1069)

theorem OfferF.interpolate (h : 0≤θ) (h' : θ≤1) (he : 0<e)
    (h₀ : OfferF b u a w l e x y) (h₁ : OfferF b u a w l e x' y') :
    OfferF b u a w l e (blend θ x x') (blend θ y y') := by
  have hx := h₀.step
  have hx' := h₁.step
  have hy := h₀.above
  have hy' := h₁.above
  have hp : 0<y := by linarith only [hx,hy]
  have hp' : 0<y' := by linarith only [hx',hy']
  have ht : 0<x+1 := by linarith only [hx]
  have ht' : 0<x'+1 := by linarith only [hx']
  have hz : (0:ℚ)<e := by exact_mod_cast he
  have hY : blend θ (y/1069) (y'/1069)=blend θ y y'/1069 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1069*x) (y'-1069*x') = blend θ y y'-1069*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2138*x) (2138*x')=2138*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2138*x by positivity) (show 0<2138*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (0<k ∧ 1069*k<y ∧ y≤1069*l) &&
    cutTest (fuel b u) m n (1069*m*47234) (k+1) (y-1069*k) (2138*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1069*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2138) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1069*k<y) (he : 0<e)
    (hc : Cut c m n (1069*m*47234) (k+1:ℚ) (y-1069*k) (2138*k) (y/1069))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1069*k) e (y/1069)) :
    SlashF c m n k (1069/max 47234 ((t:ℚ)*y/e)) (y/1069) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1069-k=(y-1069*k)/1069 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    push_cast
    field_simp
    <;> ring
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    push_cast
    field_simp
    <;> ring

theorem OfferF.slope (he : 0<e) (h : OfferF b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1069=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1069/κ,y/1069,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
    ?_,?_,?_,slashF h.step h.above he h.gain h.bend⟩
  · field_simp
  · field_simp
  · have he' : (0:ℚ)<e := by exact_mod_cast he
    have hz : (hazard u:ℚ)*y≤κ*e := (div_le_iff₀ he').mp (le_max_right ..)
    field_simp
    linarith only [hz]


open Tests
variable {μ τ : ℚ}
theorem SlashF.toll (hp : core b u) (hl : l<4000000) (hμ : 0<μ) (hk₀ : 0<k) (hk : k<τ)
    (hh : SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ) :
    Deck.sharpened l k μ τ (timberPrice b u a w) (timberPrice b u (b-1) (u-2)) ≤
      1000000*((fuel b u:ℚ)+4) := by
  let x := (k:ℚ)+1
  let D := μ*(2*k)*(τ-k)
  have hx : 0<x := by unfold x;positivity
  have hτ := (Nat.cast_nonneg _).trans_lt hk
  have hD : 0<D := mul_pos (mul_pos hμ (by positivity)) (sub_pos.mpr hk)
  have h₀ : 2*(l:ℚ)*timberPrice b u a w ≤ 1000000*(timberBoth b u a w l:ℚ) := by
    unfold timberBoth
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp a w)
      (show (0:ℚ)≤2*l by positivity)]
  have h₁ : x*l*timberPrice b u (b-1) (u-2) ≤ 1000000*x*(timberDrift b u l:ℚ) := by
    unfold timberDrift timberBillRate
    push_cast
    linarith only [mul_le_mul_of_nonneg_left (timberPrice_le hp (b-1) (u-2))
      (show (0:ℚ)≤x*l by positivity)]
  have h₂ : (l:ℚ)≤4000000 := by exact_mod_cast hl.le
  have h₃ := add_le_add (add_le_add h₂ (div_le_div_of_nonneg_right h₀ hD.le))
    (div_le_div_of_nonneg_right (add_le_add h₀ h₁) (mul_nonneg hx.le hτ.le))
  refine h₃.trans ?_
  have he : (1000000*(timberBoth b u a w l:ℚ)+1000000*x*(timberDrift b u l:ℚ))/(x*τ) =
      1000000*((timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ) := by
    field_simp
  rw [he,mul_div_assoc]
  change (timberBoth b u a w l:ℚ)/(x*τ)+(timberDrift b u l:ℚ)/τ+(timberBoth b u a w l:ℚ)/D<_ at hh
  linarith only [hh]

def SuitableF (b u a w l e q t r : ℕ) := ∃ (k:ℕ) (y:ℚ),
  q*t<6*radius u*(k+1) ∧ y<r+1 ∧ OfferF b u a w l e k y


end Pine71.Swell.Timber
end

set_option autoImplicit false
set_option maxHeartbeats 480000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}

theorem OfferF.segment (he : 0<e) (hi : i<j) (hx : x≤y) (hk : k≤j)
    (h₀ : OfferF b u a w l e i x) (h₁ : OfferF b u a w l e j y) :
    ∃ (s:ℕ) (z:ℚ),k≤s ∧ z<((x+(k-i)*(y-x)/(j-i):ℕ):ℚ)+1 ∧
      OfferF b u a w l e s z := by
  by_cases h : k≤ i
  · refine ⟨i,x,h,?_,h₀⟩
    rw [Nat.sub_eq_zero_of_le h,zero_mul,Nat.zero_div,Nat.add_zero]
    linarith
  have hp : 0<j-i := Nat.sub_pos_of_lt hi
  let θ : ℚ := (k-i:ℕ)/(j-i:ℕ)
  have hD : (0:ℚ)<(j-i:ℕ) := by exact_mod_cast hp
  have ht : 0≤θ := by unfold θ;positivity
  have ht' : θ≤1 := by
    rw [show θ=((k-i:ℕ):ℚ)/(j-i:ℕ) from rfl,div_le_iff₀ hD,one_mul]
    exact_mod_cast (Nat.sub_le_sub_right hk i)
  have hI : blend θ i j = k := by
    have hd : (0:ℚ)<(j:ℚ)-i := sub_pos.mpr (by exact_mod_cast hi)
    unfold blend θ
    rw [Nat.cast_sub (by omega : i≤k),Nat.cast_sub hi.le]
    field_simp
    ring
  have hY : blend θ x y = (x:ℚ)+((k-i)*(y-x):ℕ)/(j-i:ℕ) := by
    unfold blend θ
    rw [Nat.cast_mul,Nat.cast_sub hx]
    ring
  refine ⟨k,blend θ x y,le_rfl,?_,hI ▸ OfferF.interpolate ht ht' he h₀ h₁⟩
  rw [hY,Nat.cast_add,add_assoc]
  exact add_lt_add_right (rounded _ _ hp) _

end Pine71.Swell.Timber
end
end TimberTurn

section TimberCard
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 22000
noncomputable section
namespace Pine71.Swell.Timber
open Finset
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w : ℕ}
variable {x y : ℕ} {xs : List Node}


def pairTest (b u a w l e i x j y : ℕ) :=
  (nodeTest b u a w l e i x && nodeTest b u a w l e j y) ||
  (nodeTestF b u a w l e i x && nodeTestF b u a w l e j y)

def chainMix (b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius u)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      chainMix b u a w l e j y xs

theorem march_mix (he : 0<e) (hk : k≤u*w/(6*radius u))
    (h : chainMix b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [chainMix,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [chainMix,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Mixed (b u a w l e q t r : ℕ) :=
  Suitable b u a w l e q t r ∨ SuitableF b u a w l e q t r

theorem bdr_mix (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : chainMix b u a w l e i x xs=true) :
    Mixed b u a w l e q t (bdr u q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := march_mix he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius u := by unfold radius;split <;> decide
  have hx : q*t < 6*radius u*(s+1) := by
    rw [Nat.mul_comm (6*radius u)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact hh.imp (fun h => ⟨s,z,hx,hz,h⟩) (fun h => ⟨s,z,hx,hz,h⟩)

def pageMix (b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && chainMix b u a w l e i x xs

end Pine71.Swell.Timber
end


set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 26000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Finset Banner
open scoped Classical
variable {a b c d e h i j k l m n p q r s t u v w x y z : ℕ} {cuts : List ℕ} {xs : List Node}

structure Basics (b u a w l e : ℕ) : Prop where
  floor : floorCash u≤fuel b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<4000000
  positive : 0<e
  large : w≤a
  residual : w-u≤a-b

theorem page_basic (h : pageMix b u a w l e i x xs=true) :
    Basics b u a w l e ∧ chainMix b u a w l e i x xs=true := by
  rw [pageMix,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

end Pine71.Swell.Timber
end
end TimberCard

noncomputable section
namespace Pine71.Swell.Timber
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r p f l e c t q i j x : ℕ} {xs : List Node}


structure Brook (b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  main : f≠2
  supply : ∃ v : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive hu ht hc'⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

end Pine71.Swell.Timber
end
end UnitTimberOffer

section UnitTimberSelect
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
/-! Every interpolated polynomial must exhaust the regular sample budget. -/
set_option maxHeartbeats 2300000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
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

theorem fuel_le (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4)+Layers.discard b u₁ ≤ budget b u₁ := by
  have h : 720*(1000000*(fuel b u₁+4))+Tests.fee b u₁ b u₁≤720*budget b u₁ := by
    have hh : 0 < floorCash u₁ := by unfold floorCash;split_ifs <;> omega
    have he := hh.trans_le hx
    unfold fuel at he ⊢
    omega
  have h' : 720*(1000000*((fuel b u₁:ℚ)+4))+(Tests.fee b u₁ b u₁:ℚ)≤720*(budget b u₁:ℚ) := by
    exact_mod_cast h
  rw [fee_eq] at h'
  unfold Layers.discard
  linarith only [h']

theorem clear_price (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁) :
    1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card ∧
    60000000000000000 ≤ (clearSet H J I₀).card ∧
      (vertical u₁ ≤ 7 ∨ vertical u₁ ≤ 13 ∧ 90000000000000000 ≤ (clearSet H J I₀).card ∨ vertical u₁ ≤ 19 ∧ 155000000000000000 ≤ (clearSet H J I₀).card ∨ 185000000000000000 ≤ (clearSet H J I₀).card) := by
  have hs := h.singular g.toSetup
  have hc : ((I₀.filter (fun z => eval (J z) (pderiv 3 H)=0)).card:ℚ) +
      (clearSet H J I₀).card = I₀.card := by
    exact_mod_cast card_filter_add_card_filter_not (s:=I₀)
      (fun z => eval (J z) (pderiv 3 H)=0)
  have ht : 1000000*((fuel b u₁:ℚ)+4) < (clearSet H J I₀).card := by
    linarith only [hs,hc,fuel_le hx,(Nat.cast_lt.mpr hn : (budget b u₁:ℚ)<I₀.card)]
  refine ⟨ht,?_⟩
  have h₁ : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card := by exact_mod_cast ht
  unfold floorCash at hx
  split at hx
  next he => exact ⟨by omega,Or.inl (by rw [he];decide)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩)⟩
  split at hx
  · exact ⟨by omega,Or.inr (Or.inr (Or.inl ⟨by unfold vertical;split <;> omega,by omega⟩))⟩
  exact ⟨by omega,Or.inr (Or.inr (Or.inr (by omega)))⟩

theorem regular (h : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom) :
    ∃ (B₁ : Box Coord) (v₀ : K → Scale Φ),Tile B₁ (timberX b u₁) (timberY u₁) ∧
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((timberRate b u₁:ℚ)^2) (117820/6) := by
  have hs : clearSet H J I₀⊆I₀ := filter_subset _ _
  have ht := (clear_price h g hn hx).2
  have hh := h.restrict hs (card_pos.mp (by have := ht.1;omega))
  have he : ∀ z∈clearSet H J I₀,eval (J z) (pderiv 3 H)≠0 := fun z hz => (mem_filter.mp hz).2
  have hv : 0 < timberY u₁ := by unfold timberY;omega
  have hs' : timberY u₁ < timberX b u₁ := by unfold timberX timberY;omega
  obtain ⟨B,hB⟩ := tile hv hs'
  have h₃ : pderiv 3 (pderiv 3 H)=0 := (split_linear htop).1.silent (by decide)
  have hm := hh.model hB.toRoom
  have hJ := g.jets.sub hh.inside (le_refl 3)
  rw [g.base_eq] at hJ
  have hcount : 90000000000000000 ≤ (clearSet H J I₀).card := by
    have hc : 1000000*(fuel b u₁+4) < (clearSet H J I₀).card :=
      by exact_mod_cast (clear_price h g hn hx).1
    omega
  have hv' : 3 ≤ timberY u₁ := by unfold timberY;omega
  have hs : b-1 ≤ timberX b u₁ := le_max_right ..
  have hmax : timberX b u₁ ≤ 19 := by unfold timberX; omega
  have hcut := hJ.timber_surface g.properties g.rates hcount h.prime hr hh.vanishes he hB.speed
    hm.law hx'.1 hs hx'.2.2.1 hv' (by unfold timberY;omega) h₃ hs'.le hmax
  have h₁ := g.rates.bounds.2.2.2.1
  have h₂ := g.rates.bounds.2.2.2.2.2.2.2.2.2.1
  have hcur : RateCap (B.chart E) (Ideal.span {H}) (clearSet H J I₀) J (fun _ => 1) 1 ((g.rate.c:ℚ)/6) := by
    have hreg := fun z hz => Coast.simple_regular (hJ.aligned z hz) (hh.vanishes z hz) (he z hz) h₃
    have hsmall : (Coast.simple H g.d).Small B.S (timberX b u₁) := by
      rw [hB.speed.first]
      exact Coast.simple_small (WeightCap.of_total hm.law.ordinary) (after_one 3) hs hB.speed.ordinary
    have hind : (Coast.simple H g.d).Small B.T (timberY u₁) := by
      rw [hB.speed.second]
      exact Coast.simple_small hm.law.index (after_index 3) (by change u₁-3+1≤u₁-2;omega) (Nat.zero_le _)
    have hc := (Coast.simple H g.d).onCurve hreg hJ.init hJ.constant hJ.unit hJ.char hJ.fresh
      hJ.inside hJ.inj hB.speed.pos hsmall hind hB.speed.horizontal hB.speed.vertical
    refine hc.all g.rates (by omega) (by omega) ?_
    simpa only [Motion.flow,Coast.simple,eval_X] using hJ.values
  have hy : (g.rate.c:ℚ)+1≤117820 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hcur' := hcur.mono (div_le_div_of_nonneg_right (by linarith : (g.rate.c:ℚ)≤117820) (by positivity))
  have h₂ : 0<∑ _z∈clearSet H J I₀,(1:ℕ) := by simpa using card_pos.mpr hh.nonempty
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((88280:ℚ)^2/(6:ℚ)^2) (117820/(6:ℚ)) :=
    ⟨h.prime,hB.toStandard,fun z hz => by rw [thick_one,aeval_eq_eval];exact hh.vanishes z hz,
      h₂,hcut,hcur',by positivity,by positivity⟩
  obtain ⟨v,hv⟩ := has_setting (A₀:=((timberRate b u₁:ℚ)^2)) (l₀:=6) hφ hf
    (h.model hB.toRoom) (by decide) (by simpa only [timberRate,Nat.cast_ofNat] using hT) he
  exact ⟨B,v,hB,hv⟩

theorem select (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < shared l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
    1000000*((fuel b u₁:ℚ)+4) < sharpened l k μ τ (timberPrice b u₁ a w)
      (timberPrice b u₁ (b-1) (u₁-2)) := by
  let _ : CharP Φ 2130706433 := charP_of_injective_ringHom (algebraMap E Φ).injective _
  have hsep : φ (pderiv 3 H)≠0 := fun he =>
    partial_out hh.derivative (Ideal.mem_span_singleton.mpr ((hφ _).mp he))
  obtain ⟨δ,hd⟩ := has_shift hφ hf g.d
  obtain ⟨B,v,hB,hSet⟩ := regular hh g hn hx hp hr hx' htop hφ hf
  have hv : Plane.Multiplicity φ δ (radius u₁) := by
    unfold radius
    split
    · subst u₁
      exact Plane.mixed_multiplicity hφ hf hsep hd hSet.model.law (hm rfl)
    · exact Plane.single φ δ
  have hb : H.totalDegree<2130706433 := hh.degree.le.trans_lt (hh.small.trans_lt (by decide))
  rw [←hh.degree] at hsmall
  have hguard := Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    hslant
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectB (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (h₀ : h≠0) (hroof : h∈Banner.roof φ l a w (n+1))
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w l e (Banner.width H) n r)
    (hd : d≤1069) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp page.bound hμ hk).not_gt
      (select hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp page.bound hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hx' htop hm hφ hf ρ h₀ hroof page.small page.bound
        hμ hk₀ hk hτ hu ?_)
    intro z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht z hz i j h₅ h₆


end Pine71.Swell.Timber
end
end
end UnitTimberSelect

section UnitShoreRoof
set_option autoImplicit false
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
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

variable {bdr : ℕ → ℕ}


variable [Fintype ι] [CharP k 2130706433]

theorem interpolateShore (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementR t₀ a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ c) :
    ∃ t≤w,∃ y ∈ towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      (bdr t),y ∈ roof φ l a w (t+1) ∧ y≠0 := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementR hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,y,hy,hs,hn⟩ := sieveC (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => Clipped.roof_finiteC) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht h₁
  refine ⟨t,hw,y,?_,Clipped.widen_roof φ hs,hn⟩
  refine Submodule.span_mono (Set.image_mono ?_) hy
  intro P h
  exact ⟨store_sub h.1,h.2⟩

end Pine71.Bevel
end
end

noncomputable section
namespace Pine71.Swell.Timber
open Finset Contact Biv Clipped Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r v l e c t q i j x : ℕ} {xs : List Node}

structure StreamCard (b u r v a w z l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∀ q,3≤q → q≤min u v → ∃ f : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤c ∧
      ∀ t≤w,Mixed b u a w l e q t (f t)

theorem streamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rillCheck a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => ⟨bdr u q i x xs,?_,fun t ht => bdr_mix ha'.positive (le_min_iff.mp hu).1 ht hc'⟩⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)

end Pine71.Swell.Timber
end
end UnitShoreRoof

section UnitBirchPath
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Pine71.Swell.Timber
open Finset Contact Biv DoubleCut Koala73.Geometry.HalyardP16
open scoped Classical
variable {a b u w z r p f l e c t q i j x v k : ℕ} {xs : List Node}

def pathCheck (v b u a w l e i x : ℕ) : List Node → Bool
  | [] => decide (u*w/(6*radius v)≤ i) &&
      (nodeTest b u a w l e i x || nodeTestF b u a w l e i x)
  | ⟨j,y⟩ :: xs => decide (i<j ∧ x≤y) && pairTest b u a w l e i x j y &&
      pathCheck v b u a w l e j y xs

theorem path_march (he : 0<e) (hk : k≤u*w/(6*radius v))
    (h : pathCheck v b u a w l e i x xs=true) :
    ∃ (s:ℕ) (z:ℚ), k≤s ∧ z<(march k i x xs:ℚ)+1 ∧
      (Offer b u a w l e s z ∨ OfferF b u a w l e s z) := by
  induction xs generalizing i x with
  | nil =>
    rw [pathCheck,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    refine ⟨i,x,hk.trans h.1,by rw [march];linarith,?_⟩
    exact h.2.imp (node_sound he) (node_soundF he)
  | cons p xs ih =>
    rcases p with ⟨j,y⟩
    rw [pathCheck,Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hi,hx⟩,hj⟩,hh⟩ := h
    rw [march]
    split
    next hkj =>
      rw [pairTest,Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true] at hj
      rcases hj with h₀|h₁
      · obtain ⟨s,z,hk,hz,ho⟩ := Offer.segment he hi hx hkj (node_sound he h₀.1) (node_sound he h₀.2)
        exact ⟨s,z,hk,hz,Or.inl ho⟩
      obtain ⟨s,z,hk,hz,ho⟩ := OfferF.segment he hi hx hkj (node_soundF he h₁.1) (node_soundF he h₁.2)
      exact ⟨s,z,hk,hz,Or.inr ho⟩
    exact ih hh

def Quote (v b u a w l e q t r : ℕ) :=
  ∃ (k:ℕ) (y:ℚ), q*t<6*radius v*(k+1) ∧ y<r+1 ∧
    (Offer b u a w l e k y ∨ OfferF b u a w l e k y)

theorem path_quote (he : 0<e) (hq : q≤u) (ht : t≤w)
    (h : pathCheck v b u a w l e i x xs=true) :
    Quote v b u a w l e q t (bdr v q i x xs t) := by
  obtain ⟨s,z,hs,hz,hh⟩ := path_march he
    (Nat.div_le_div_right (Nat.mul_le_mul hq ht)) h
  have hr : 0<6*radius v := by unfold radius;split <;> decide
  have hx : q*t < 6*radius v*(s+1) := by
    rw [Nat.mul_comm (6*radius v)]
    exact (Nat.div_lt_iff_lt_mul hr).mp (Nat.lt_succ_of_le hs)
  exact ⟨s,z,hx,hz,hh⟩

def pathTest (v b u a w l e i x : ℕ) (xs : List Node) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) && pathCheck v b u a w l e i x xs

theorem path_basic (h : pathTest v b u a w l e i x xs=true) :
    Basics b u a w l e ∧ pathCheck v b u a w l e i x xs=true := by
  rw [pathTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩

theorem shiftWide (hu : q≤u) (hr : q≤2*f+r) (hz : r≤z)
    (hi : 2*f≤q) (hf : f≤p) (hd : f≤b) (hq : q≤3*f)
    (hu' : u≤w) (hb : b≤a) (t : ℕ) :
    (rowC (a-b) (w-u) (z-r) (p-f) 3 q t).card ≤ (rowC a w z p 3 0 t).card := by
  let y : Shape := Finsupp.single 2 (3*f-q) + Finsupp.single 3 (q-2*f)
  refine card_le_card_of_injOn (fun x => x+y) ?_ (fun _ _ _ _ he => add_right_cancel he)
  intro x hx
  change x ∈ rowC (a-b) (w-u) (z-r) (p-f) 3 q t at hx
  rw [rowC,mem_filter,Hinge.inside,ord_eq,deg_eq,mark_eq,if_neg (by decide : ¬(3:ℕ)=2)] at hx
  change x+y ∈ rowC a w z p 3 0 t
  rw [rowC,mem_filter,Hinge.inside,ord_eq,deg_eq,mark_eq,if_neg (by decide : ¬(3:ℕ)=2)]
  simp only [y,Finsupp.add_apply,Finsupp.single_apply]
  norm_num at *
  omega

def wideCost (a w z p b u r f q t : ℕ) :=
  (rowC a w z p 3 0 t).card - (rowC (a-b) (w-u) (z-r) (p-f) 3 q t).card

theorem wideSound (ha : BrookFits a w z p) (ht : BrookFits (a-b) (w-u) (z-r) (p-f))
    (hu : q≤u) (hr : q≤2*f+r) (hz : r≤z)
    (hi : 2*f≤q) (hf : f≤p) (hd : f≤b) (hq : q≤3*f) (hu' : u≤w) (hb : b≤a) :
    (brookPlan a w z p b u r f q).Sound (wideCost a w z p b u r f q) := by
  refine ⟨by exact Nat.succ_pos 5,?_,?_⟩
  · intro t
    have hc := shiftWide hu hr hz hi hf hd hq hu' hb t
    simp only [brookPlan,brookEval_eq ha.tall (by decide : (3:ℕ)≠2),brookEval_eq ht.tall (by decide : (3:ℕ)≠2),
      wideCost,Nat.cast_sub hc,mul_sub]
  intro i j hh
  simp only [brookPlan,Bool.and_eq_true] at hh ⊢
  exact (brook_series ha.tall ha.ends ha.cap hh.1).sub (brook_series ht.tall ht.ends ht.cap hh.2)

def wideCheck (v a w z p b u r f q i x c : ℕ) (xs : List Node) :=
  match (brookPlan a w z p b u r f q).scaled w v q 0 i x xs with
  | none => false
  | some v => decide (v ≤ c)

structure Settle (v b u r f q a w z p l e c : ℕ) : Prop extends Basics b u a w l e where
  supply : ∃ V : ℕ → ℕ,
    (∑ t ∈ range (w+1),wideCost a w z p b u r f q t*V t)≤c ∧
      ∀ t≤w,Quote v b u a w l e q t (V t)

theorem settle (h : pathTest v b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : wideCheck v a w z p b u r f q i x c xs=true) :
    Settle v b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := path_basic h
  refine ⟨ha',bdr v q i x xs,?_,fun t ht => path_quote ha'.positive hu ht hc'⟩
  unfold wideCheck at hc
  split at hc
  · contradiction
  rename_i y hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (wideSound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)

end Pine71.Swell.Timber
end
end UnitBirchPath

end PackP16TimberPrice

section PackP16Slateord9_17
set_option linter.all false
set_option Elab.async false

section UnitSlateord9_17
-- TripleChain

set_option autoImplicit false

section TripleChain
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


theorem gone {i : Coord} (h : weightedTotalDegree Fin.val H < i.val) : pd i H = 0 := by
  apply pderiv_eq_zero_of_notMem_vars
  intro hx
  obtain ⟨x,hx,hi⟩ := (mem_vars_iff_mem_support _).mp hx
  have he := Finset.le_sup (f:=Finsupp.weight Fin.val) hx
  have he' : Finsupp.weight Fin.val x < i.val := lt_of_le_of_lt he h
  change Contact.ord x < i.val at he'
  rw [Contact.ord_eq] at he'
  rw [Finsupp.mem_support_iff] at hi
  fin_cases i <;> simp at hi he' <;> omega

theorem zero3 (i j q : Coord) (hw : Raw.index H ≤ 6) (hp : 6 < i.val+j.val+q.val) :
    pd i (pd j (pd q H)) = 0 := by
  apply gone
  have h := (weightedTotalDegree_pderiv_le_sub Fin.val j (pd q H)).trans
    (Nat.sub_le_sub_right ((weightedTotalDegree_pderiv_le_sub Fin.val q H).trans
      (Nat.sub_le_sub_right hw _)) _)
  exact h.trans_lt (by omega)

theorem lp (i : Coord) (n : ℕ) : pd i (lineX α^n) = 0 := by
  rw [lineX,←map_pow,pderiv_C]
theorem l1 (i : Coord) : pd i (lineX α) = 0 := by rw [lineX,pderiv_C]
theorem numeral (i : Coord) (n : ℕ) [n.AtLeastTwo] : pd i (ofNat(n):Form k) = 0 := by
  rw [←map_ofNat cc,pderiv_C]

theorem jet0_var (i : Coord) :
    pd 0 (tube α β (xx i)) = lineX α^1 * tube α β (pd 0 (xx i)) + tube α β (pd 1 (xx i)) := by
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,numeral] <;> ring

theorem jet0 (P : Form k) :
    pd 0 (tube α β P) = lineX α^1 * tube α β (pd 0 P) + tube α β (pd 1 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    rw [hf,hg]
    ring
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    rw [hf,jet0_var]
    ring

theorem jet1_var (i : Coord) :
    pd 1 (tube α β (xx i)) = lineX α^2 * tube α β (pd 0 (xx i)) + (-2)*tube α β (pd 2 (xx i)) := by
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,numeral] <;> ring

theorem jet1 (P : Form k) :
    pd 1 (tube α β P) = lineX α^2 * tube α β (pd 0 P) + (-2)*tube α β (pd 2 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    rw [hf,hg]
    ring
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    rw [hf,jet1_var]
    ring

theorem jet2_var (i : Coord) :
    pd 2 (tube α β (xx i)) = lineX α^3 * tube α β (pd 0 (xx i)) + 6*tube α β (pd 3 (xx i)) := by
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,numeral] <;> ring

theorem jet2 (P : Form k) :
    pd 2 (tube α β P) = lineX α^3 * tube α β (pd 0 P) + 6*tube α β (pd 3 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    rw [hf,hg]
    ring
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    rw [hf,jet2_var]
    ring

theorem jet3_var (i : Coord) :
    pd 3 (tube α β (xx i)) = lineX α^4 * tube α β (pd 0 (xx i)) := by
  fin_cases i <;> simp [tube_X,lead,lineX,pderiv_X,numeral] <;> ring

theorem jet3 (P : Form k) :
    pd 3 (tube α β P) = lineX α^4 * tube α β (pd 0 P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add F G hf hg =>
    simp only [map_add]
    rw [hf,hg]
    ring
  | mul_X F i hf =>
    simp only [map_mul,pderiv_mul,map_add]
    rw [hf,jet3_var]
    ring


end Triple
end Pine71.Contact
end
end TripleChain

section TripleCrest
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


/-- This linear combination uses all third derivatives of jet weight six. -/
def crest (H : Form k) : Form k :=
  -(8 * pd 2 (pd 2 (pd 2 H)) + 72 * pd 1 (pd 2 (pd 3 H)) + 108 * pd 0 (pd 3 (pd 3 H)))

theorem crest_identity (hw : Raw.index H ≤ 6) :
    lineX α^2 * tube α β (crest H) =
    lineX α^2 * pd 1 (pd 1 (pd 1 (tube α β H)))
    + 6 * lineX α^2 * pd 0 (pd 1 (pd 2 (tube α β H)))
    - 6 * lineX α * pd 1 (pd 1 (pd 2 (tube α β H)))
    - 6 * lineX α * pd 0 (pd 2 (pd 2 (tube α β H)))
    - 6 * lineX α * pd 0 (pd 1 (pd 3 (tube α β H)))
    + 3 * pd 1 (pd 2 (pd 2 (tube α β H)))
    + 3 * pd 1 (pd 1 (pd 3 (tube α β H)))
    + 6 * pd 0 (pd 2 (pd 3 (tube α β H)))
    - lineX α^8 * tube α β (pd 0 (pd 0 (pd 0 H))) := by
  have h1 := zero3 1 3 3 hw (by decide)
  have h2 := zero3 2 2 3 hw (by decide)
  have h3 := zero3 2 3 3 hw (by decide)
  simp only [crest,map_neg,map_add,map_mul,map_ofNat,jet0,jet1,jet2,jet3,pderiv_mul,
    numeral,lp,l1,zero_mul,add_zero,zero_add,pderiv_comm,h1,h2,h3,map_zero]
  ring1

theorem crest_drop (hw : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H) :
    lineX α^(min m 8 - 2) ∣ tube α β (crest H) := by
  refine cancel_line (m:=min m 8) (w:=2) ?_
  rw [crest_identity hw]
  have h' := dvd_trans (pow_dvd_pow (lineX α) (min_le_left m 8)) h
  have hz (i j l : Coord) : lineX α^(min m 8) ∣ pd i (pd j (pd l (tube α β H))) :=
    partial_local _ (partial_local _ (partial_local _ h'))
  have ht (a b c : Coord) (s : Form k) :
      lineX α^(min m 8) ∣ s * pd a (pd b (pd c (tube α β H))) :=
    dvd_mul_of_dvd_right (hz _ _ _) _
  have hs (a b c : Coord) (s t : Form k) :
      lineX α^(min m 8) ∣ s * t * pd a (pd b (pd c (tube α β H))) := ht _ _ _ _
  exact dvd_sub (dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_add
    (ht 1 1 1 _) (hs 0 1 2 _ _)) (hs 1 1 2 _ _)) (hs 0 2 2 _ _)) (hs 0 1 3 _ _))
    (ht 1 2 2 _)) (ht 1 1 3 _)) (ht 0 2 3 _))
    (dvd_trans (pow_dvd_pow (lineX α) (min_le_right m 8)) (dvd_mul_right ..))

end Triple
end Pine71.Contact
end
end TripleCrest
end UnitSlateord9_17

section UnitSlateord9_24
-- TripleRise

set_option autoImplicit false

section TripleRise
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


def iter (i : Coord) (n : ℕ) (H : Form k) : Form k := (pd i)^[n] H

@[simp] theorem iter_zero (i : Coord) (H : Form k) : iter i 0 H = H := rfl
theorem iter_next (i : Coord) (n : ℕ) (H : Form k) :
    iter i (n+1) H = iter i n (pd i H) := by rw [iter,Function.iterate_succ_apply];rfl
theorem iter_more (i : Coord) (n : ℕ) (H : Form k) :
    iter i (n+1) H = pd i (iter i n H) := by rw [iter,Function.iterate_succ_apply'];rfl

theorem iter_pd (i j : Coord) (n : ℕ) (H : Form k) :
    iter i n (pd j H) = pd j (iter i n H) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,pderiv_comm i j,iter_more]

theorem iter_plus (i : Coord) (n : ℕ) (F G : Form k) :
    iter i n (F+G) = iter i n F + iter i n G := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,map_add,iter_more,iter_more]

theorem iter_factor (i : Coord) (n : ℕ) (x : Polynomial k) (F : Form k) :
    iter i n (cc x*F) = cc x * iter i n F := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,pderiv_C_mul,iter_more]

theorem iter_jet (n : ℕ) (H : Form k) :
    iter 0 (n+1) (tube α β H) =
      lineX α * iter 0 n (tube α β (pd 0 H)) + iter 0 n (tube α β (pd 1 H)) := by
  rw [iter_next,jet0,pow_one,iter_plus,lineX,iter_factor]

theorem iter_clean (i : Coord) (n : ℕ) (h : lineX α^m ∣ F) : lineX α^m ∣ iter i n F := by
  induction n with
  | zero => exact h
  | succ n ih => rw [iter_more];exact partial_local i ih

theorem index_lo (i : Coord) (ho : Raw.index H ≤ r) : Raw.index (pd i H) ≤ r - i.val :=
  (weightedTotalDegree_pderiv_le_sub Fin.val i H).trans (Nat.sub_le_sub_right ho _)

theorem rise (n r : ℕ) (H : Form k) (ho : Raw.index H ≤ r) :
    ∃ B : Form k, lineX α^r * iter 0 n (tube α β H) =
      lineX α^n * ((n.choose r : Form k) * tube α β (iter 0 (n-r) (iter 1 r H)) + lineX α * B) := by
  induction n generalizing r H with
  | zero =>
    cases r with
    | zero => exact ⟨0,by simp⟩
    | succ r => exact ⟨lineX α^r * tube α β H,by simp [pow_succ'];ring⟩
  | succ n ih =>
    have h0 : Raw.index (pd 0 H) ≤ r := index_lo 0 ho
    rw [iter_jet]
    cases r with
    | zero =>
      have h1 : pd 1 H = 0 := gone (show Raw.index H < (1:Coord).val by exact lt_of_le_of_lt ho (by decide))
      obtain ⟨B,hB⟩ := ih 0 _ h0
      have he : iter 0 n (0:Form k) = 0 := by
        clear ih hB
        induction n with
        | zero => rfl
        | succ n ih => rw [iter_more,ih,map_zero]
      refine ⟨B,?_⟩
      simp only [h1,map_zero,he,Nat.choose_zero_right,Nat.cast_one,iter_zero,Nat.sub_zero,pow_zero,
        one_mul,add_zero] at hB ⊢
      rw [hB,iter_next,pow_succ']
      ring
    | succ r =>
      have h1 : Raw.index (pd 1 H) ≤ r := (index_lo 1 ho).trans (by simp)
      obtain ⟨B,hB⟩ := ih (r+1) _ h0
      obtain ⟨C',hC⟩ := ih r _ h1
      refine ⟨B+C',?_⟩
      rw [mul_add,show lineX α^(r+1)*(lineX α * iter 0 n (tube α β (pd 0 H))) =
        lineX α * (lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
        hB,pow_succ' (lineX α) r,mul_assoc,hC,
        Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub,iter_next 1 r H]
      rw [iter_pd 1 0 (r+1) H,iter_next 1 r H,←iter_next 0]
      by_cases hl : r<n
      · rw [show n-(r+1)+1 = n-r by omega,pow_succ' (lineX α) n]
        ring
      rw [Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero,pow_succ' (lineX α) n]
      ring

end Triple
end Pine71.Contact
end
end TripleRise

section QuadHead
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


theorem zero4 (i j q z : Coord) (hw : Raw.index H ≤ 6)
    (hp : 6 < i.val+j.val+q.val+z.val) (hl : 0 < i.val) :
    pd i (pd j (pd q (pd z H))) = 0 := by
  apply gone
  have h := index_lo j (index_lo q (index_lo z hw))
  exact h.trans_lt (by omega)

def fourth (H : Form k) : Form k :=
   24 * pd 1 (pd 1 (pd 2 (pd 2 (H)))) +
   32 * pd 0 (pd 2 (pd 2 (pd 2 (H)))) +
   24 * pd 1 (pd 1 (pd 1 (pd 3 (H)))) +
   288 * pd 0 (pd 1 (pd 2 (pd 3 (H)))) +
   216 * pd 0 (pd 0 (pd 3 (pd 3 (H))))

theorem fourth_identity (hw : Raw.index H ≤ 6) :
    lineX α^3 * tube α β (fourth H) =
    6 * lineX α^3 * pd 0 (pd 0 (pd 1 (pd 1 (tube α β H))))
    + 4 * lineX α^3 * pd 0 (pd 0 (pd 0 (pd 2 (tube α β H))))
    - 12 * lineX α^2 * pd 0 (pd 1 (pd 1 (pd 1 (tube α β H))))
    - 36 * lineX α^2 * pd 0 (pd 0 (pd 1 (pd 2 (tube α β H))))
    - 4 * lineX α^2 * pd 0 (pd 0 (pd 0 (pd 3 (tube α β H))))
    + 3 * lineX α * pd 1 (pd 1 (pd 1 (pd 1 (tube α β H))))
    + 36 * lineX α * pd 0 (pd 1 (pd 1 (pd 2 (tube α β H))))
    + 18 * lineX α * pd 0 (pd 0 (pd 2 (pd 2 (tube α β H))))
    + 24 * lineX α * pd 0 (pd 0 (pd 1 (pd 3 (tube α β H))))
    - 4 * pd 1 (pd 1 (pd 1 (pd 2 (tube α β H))))
    - 12 * pd 0 (pd 1 (pd 2 (pd 2 (tube α β H))))
    - 12 * pd 0 (pd 1 (pd 1 (pd 3 (tube α β H))))
    - 12 * pd 0 (pd 0 (pd 2 (pd 3 (tube α β H))))
    + lineX α^9 * tube α β (pd 0 (pd 0 (pd 0 (pd 0 (H))))) := by
  have z0133 := zero3 1 3 3 hw (by decide)
  have z0223 := zero3 2 2 3 hw (by decide)
  have z0233 := zero3 2 3 3 hw (by decide)
  have z1123 := zero4 1 1 2 3 hw (by decide) (by decide)
  have z1133 := zero4 1 1 3 3 hw (by decide) (by decide)
  have z1222 := zero4 1 2 2 2 hw (by decide) (by decide)
  have z1223 := zero4 1 2 2 3 hw (by decide) (by decide)
  have z1233 := zero4 1 2 3 3 hw (by decide) (by decide)
  have z2222 := zero4 2 2 2 2 hw (by decide) (by decide)
  have z2223 := zero4 2 2 2 3 hw (by decide) (by decide)
  simp only [fourth,map_neg,map_add,map_mul,map_ofNat,jet0,jet1,jet2,jet3,pderiv_mul,
    numeral,lp,l1,zero_mul,add_zero,zero_add,pderiv_comm,map_zero,z0133,z0223,z0233,z1123,z1133,z1222,z1223,z1233,z2222,z2223]
  ring1

theorem fourth_drop (hw : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H) :
    lineX α^(min m 9 - 3) ∣ tube α β (fourth H) := by
  refine cancel_line (m:=min m 9) (w:=3) ?_
  rw [fourth_identity hw]
  have h' := dvd_trans (pow_dvd_pow (lineX α) (min_le_left m 9)) h
  have ht (i j l o : Coord) (s : Form k) :
      lineX α^(min m 9) ∣ s * pd i (pd j (pd l (pd o (tube α β H)))) :=
    dvd_mul_of_dvd_right (partial_local _ (partial_local _ (partial_local _ (partial_local _ h')))) _
  exact dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_sub (dvd_add (dvd_add (dvd_add (dvd_add (dvd_sub (dvd_sub (dvd_sub (dvd_add (ht 0 0 1 1 _) (ht 0 0 0 2 _)) (ht 0 1 1 1 _)) (ht 0 0 1 2 _)) (ht 0 0 0 3 _)) (ht 1 1 1 1 _)) (ht 0 1 1 2 _)) (ht 0 0 2 2 _)) (ht 0 0 1 3 _)) (ht 1 1 1 2 _)) (ht 0 1 2 2 _)) (ht 0 1 1 3 _)) (ht 0 0 2 3 _))
    (dvd_trans (pow_dvd_pow (lineX α) (min_le_right m 9)) (dvd_mul_right ..))

end Triple
end Pine71.Contact
end
end QuadHead
end UnitSlateord9_24

section UnitSlateord9_23
-- TriplePeak

set_option autoImplicit false

section TriplePeak
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


/-- Leading coefficients of the repeated horizontal derivatives vanish. -/
def Sharp (α β : k) (F : Form k) (r N : ℕ) :=
  ∀ n ≤ N, lineX α^(n+1) ∣ lineX α^r * iter 0 n (tube α β F)

theorem from_order (h : lineX α^m ∣ F) (hl : n < m+r) :
    lineX α^(n+1) ∣ lineX α^r * iter 0 n F := by
  apply dvd_trans (pow_dvd_pow (lineX α) (show n+1 ≤ r+m by omega))
  rw [pow_add]
  exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)

theorem ready (h : lineX α^m ∣ tube α β H) (hl : n < m+r) : Sharp α β H r n :=
  fun _ hi => from_order h (lt_of_le_of_lt hi hl)

variable [CharP k 2130706433]

theorem small_unit (hp : 0 < n) (hc : n < 2130706433) : IsUnit (n : Form k) := by
  have hh : (n:k) ≠ 0 := (CharP.cast_eq_zero_iff k 2130706433 n).not.mpr
    (Nat.not_dvd_of_pos_of_lt hp hc)
  simpa only [map_natCast] using (isUnit_iff_ne_zero.mpr hh).map ((cc).comp Polynomial.C)

theorem strip_unit (hu : IsUnit F) (h : H ∣ F * G) : H ∣ G := by
  obtain ⟨q,hq⟩ := hu.exists_left_inv
  have ht := dvd_mul_of_dvd_right h q
  rwa [←mul_assoc,hq,one_mul] at ht

theorem at_top (hr : Raw.index H ≤ r) (hn : n≤14) (hi : r≤n) :
    lineX α^(n+1) ∣ lineX α^r * iter 0 n (tube α β H) ↔
    lineX α ∣ tube α β (iter 0 (n-r) (iter 1 r H)) := by
  obtain ⟨B,hB⟩ := rise (α:=α) (β:=β) n r H hr
  rw [hB,pow_succ,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))]
  have hh : IsUnit (n.choose r : Form k) :=
    small_unit (Nat.choose_pos hi) ((Nat.choose_le_two_pow n r).trans_lt
      ((Nat.pow_le_pow_right (by decide) hn).trans_lt (by decide)))
  constructor
  · intro h
    exact strip_unit hh ((dvd_add_left (dvd_mul_right _ B)).mp h)
  · intro h
    exact dvd_add (dvd_mul_of_dvd_right h _) (dvd_mul_right ..)

theorem Sharp.down (hh : Sharp α β H r (n+1)) (hr : Raw.index H ≤ r) (hn : n+1≤14) :
    Sharp α β (pd 0 H) r n := by
  intro a ha
  by_cases h : r≤a
  · have hx : Raw.index (pd 0 H) ≤ r := index_lo 0 hr
    apply (at_top hx (by omega) h).mpr
    have h₀ := (at_top hr (show a+1≤14 by omega) (show r≤a+1 by omega)).mp
      (hh (a+1) (by omega))
    rw [show a+1-r=a-r+1 by omega,iter_next] at h₀
    rwa [iter_pd]
  exact dvd_trans (pow_dvd_pow _ (show a+1 ≤ r by omega)) (dvd_mul_right ..)

theorem Sharp.smaller (hh : Sharp α β H r n) (hl : m≤n) : Sharp α β H r m :=
  fun a ha => hh a (ha.trans hl)

end Triple
end Pine71.Contact
end
end TriplePeak

section TripleBack
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


def Back (α : k) (F : Form k) (r n : ℕ) :=
  ∀ a ≤ n, lineX α^(a+1) ∣ lineX α^r * iter 0 a F

variable [CharP k 2130706433]
theorem Back.trim {u : Polynomial k} (hu : IsUnit (cc u))
    (h : Back α (lineX α^q * F + cc u * G) r n)
    (hf : Back α F (r+q) n) : Back α G r n := by
  intro a ha
  have h₀ := h a ha
  rw [iter_plus,iter_factor,show lineX α^q=cc ((localX α)^q) by rw [lineX,map_pow],
    iter_factor,map_pow,←lineX,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc u)] at h₀
  exact strip_unit hu ((dvd_add_right (hf a ha)).mp h₀)


theorem back2_ (h : Back α (pd 1 (tube α β (H))) r n)
    (h₀ : Back α (tube α β (pd 0 (H))) (r+2) n) :
    Back α (tube α β (pd 2 (H))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (tube α β (pd 0 (H))) + cc (-2) * (tube α β (pd 2 (H))) =
        pd 1 (tube α β (H)) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back2_1 (h : Back α (pd 1 (pd 1 (tube α β (H)))) r n)
    (h₀ : Back α (pd 1 (tube α β (pd 0 (H)))) (r+2) n) :
    Back α (pd 1 (tube α β (pd 2 (H)))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (pd 1 (tube α β (pd 0 (H)))) + cc (-2) * (pd 1 (tube α β (pd 2 (H)))) =
        pd 1 (pd 1 (tube α β (H))) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back2_11 (h : Back α (pd 1 (pd 1 (pd 1 (tube α β (H))))) r n)
    (h₀ : Back α (pd 1 (pd 1 (tube α β (pd 0 (H))))) (r+2) n) :
    Back α (pd 1 (pd 1 (tube α β (pd 2 (H))))) r n := by
  have hu : IsUnit (cc (-2)) := by
    rw [map_neg,map_ofNat]
    exact (show IsUnit (2:Form k) from by simpa using small_unit (k:=k) (n:=2) (by decide) (by decide)).neg
  refine Back.trim hu ?_ h₀
  rw [show lineX α^2 * (pd 1 (pd 1 (tube α β (pd 0 (H))))) + cc (-2) * (pd 1 (pd 1 (tube α β (pd 2 (H))))) =
        pd 1 (pd 1 (pd 1 (tube α β (H)))) by
    simp only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back3_ (h : Back α (pd 2 (tube α β (H))) r n)
    (h₀ : Back α (tube α β (pd 0 (H))) (r+3) n) :
    Back α (tube α β (pd 3 (H))) r n := by
  have hu : IsUnit (cc (6)) := by
    rw [map_ofNat]
    exact six_unit (cc)
  refine Back.trim hu ?_ h₀
  rw [show lineX α^3 * (tube α β (pd 0 (H))) + cc (6) * (tube α β (pd 3 (H))) =
        pd 2 (tube α β (H)) by
    simp only [jet2,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

theorem back3_1 (h : Back α (pd 1 (pd 2 (tube α β (H)))) r n)
    (h₀ : Back α (pd 1 (tube α β (pd 0 (H)))) (r+3) n) :
    Back α (pd 1 (tube α β (pd 3 (H)))) r n := by
  have hu : IsUnit (cc (6)) := by
    rw [map_ofNat]
    exact six_unit (cc)
  refine Back.trim hu ?_ h₀
  rw [show lineX α^3 * (pd 1 (tube α β (pd 0 (H)))) + cc (6) * (pd 1 (tube α β (pd 3 (H)))) =
        pd 1 (pd 2 (tube α β (H))) by
    simp only [jet2,map_ofNat,pderiv_mul,map_add,numeral,
       map_neg,lp,neg_zero,zero_mul,zero_add]]
  exact h

end Triple
end Pine71.Contact
end
end TripleBack

section TripleEdge
set_option autoImplicit false
set_option maxHeartbeats 450000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem front (h : lineX α^m ∣ F) (hl : n < m+r) : Back α F r n :=
  fun _ hi => from_order h (lt_of_le_of_lt hi hl)

theorem Back.join {v : Polynomial k}
    (hf : Back α F (r+q) n) (hg : Back α G r n) :
    Back α (lineX α^q * F + cc v * G) r n := by
  intro a ha
  rw [iter_plus,iter_factor,show lineX α^q=cc ((localX α)^q) by rw [lineX,map_pow],
    iter_factor,map_pow,←lineX,mul_add,←mul_assoc,←pow_add,mul_left_comm _ (cc v)]
  exact dvd_add (hf a ha) (dvd_mul_of_dvd_right (hg a ha) (cc v))

theorem merge2 (h₀ : Back α (tube α β (pd 0 H)) (r+2) n)
    (h₂ : Back α (tube α β (pd 2 H)) r n) :
    Back α (pd 1 (tube α β H)) r n := by
  simpa only [jet1,map_neg,map_ofNat] using Back.join (v:= -2) h₀ h₂

theorem merge2_1 (h₀ : Back α (pd 1 (tube α β (pd 0 H))) (r+2) n)
    (h₂ : Back α (pd 1 (tube α β (pd 2 H))) r n) :
    Back α (pd 1 (pd 1 (tube α β H))) r n := by
  simpa only [jet1,map_neg,map_ofNat,pderiv_mul,map_add,numeral,lp,neg_zero,zero_mul,zero_add]
    using Back.join (v:= -2) h₀ h₂

theorem edge (h : lineX α^m ∣ tube α β H) (hm : n+1 ≤ m) (hn : n+3≤14)
    (ho : Raw.index H ≤ 6) :
    Sharp α β (pd 2 (pd 2 (pd 2 H))) 0 n ∧
    Sharp α β (pd 2 (pd 3 H)) 1 (n+1) := by
  have s111_ : Back α (pd 1 (pd 1 (pd 1 (tube α β (H))))) 0 n := front (r:=0) (n:=n) (partial_local 1 (partial_local 1 (partial_local 1 h))) (by omega)
  have s_ : Sharp α β (H) 6 (n+3) := front (r:=6) (n:=(n+3)) h (by omega)
  have s_0 : Sharp α β (pd 0 (H)) 6 (n+2) := Sharp.down (n:=(n+2)) (r:=6) s_ ho (by omega)
  have s_00 : Sharp α β (pd 0 (pd 0 (H))) 6 (n+1) := Sharp.down (n:=(n+1)) (r:=6) s_0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s_000 : Sharp α β (pd 0 (pd 0 (pd 0 (H)))) 6 n := Sharp.down (n:=n) (r:=6) s_00 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6)) (by omega)
  have s1_ : Back α (pd 1 (tube α β (H))) 4 (n+2) := front (r:=4) (n:=(n+2)) (partial_local 1 h) (by omega)
  have s_2 : Sharp α β (pd 2 (H)) 4 (n+2) := back2_ (r:=4) (n:=(n+2)) s1_ s_0
  have s_02 : Sharp α β (pd 0 (pd 2 (H))) 4 (n+1) := Sharp.down (n:=(n+1)) (r:=4) s_2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_20 : Sharp α β (pd 2 (pd 0 (H))) 4 (n+1) := by rw [pderiv_comm 2 0 (H)];exact s_02
  have s_020 : Sharp α β (pd 0 (pd 2 (pd 0 (H)))) 4 n := Sharp.down (n:=n) (r:=4) s_20 ((index_lo 2 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (2:Coord).val ≤ 4)) (by omega)
  have s_200 : Sharp α β (pd 2 (pd 0 (pd 0 (H)))) 4 n := by rw [pderiv_comm 2 0 (pd 0 (H))];exact s_020
  have s1_00 : Back α (pd 1 (tube α β (pd 0 (pd 0 (H))))) 4 n := merge2 (r:=4) (n:=n) s_000 s_200
  have s_002 : Sharp α β (pd 0 (pd 0 (pd 2 (H)))) 4 n := Sharp.down (n:=n) (r:=4) s_02 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4)) (by omega)
  have s11_ : Back α (pd 1 (pd 1 (tube α β (H)))) 2 (n+1) := front (r:=2) (n:=(n+1)) (partial_local 1 (partial_local 1 h)) (by omega)
  have s1_0 : Back α (pd 1 (tube α β (pd 0 (H)))) 4 (n+1) := merge2 (r:=4) (n:=(n+1)) s_00 s_20
  have s1_2 : Back α (pd 1 (tube α β (pd 2 (H)))) 2 (n+1) := back2_1 (r:=2) (n:=(n+1)) s11_ s1_0
  have s_22 : Sharp α β (pd 2 (pd 2 (H))) 2 (n+1) := back2_ (r:=2) (n:=(n+1)) s1_2 s_02
  have s_022 : Sharp α β (pd 0 (pd 2 (pd 2 (H)))) 2 n := Sharp.down (n:=n) (r:=2) s_22 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2)) (by omega)
  have s_202 : Sharp α β (pd 2 (pd 0 (pd 2 (H)))) 2 n := by rw [pderiv_comm 2 0 (pd 2 (H))];exact s_022
  have s1_02 : Back α (pd 1 (tube α β (pd 0 (pd 2 (H))))) 2 n := merge2 (r:=2) (n:=n) s_002 s_202
  have s1_20 : Back α (pd 1 (tube α β (pd 2 (pd 0 (H))))) 2 n := by rw [pderiv_comm 2 0 (H)];exact s1_02
  have s11_0 : Back α (pd 1 (pd 1 (tube α β (pd 0 (H))))) 2 n := merge2_1 (r:=2) (n:=n) s1_00 s1_20
  have s11_2 : Back α (pd 1 (pd 1 (tube α β (pd 2 (H))))) 0 n := back2_11 (r:=0) (n:=n) s111_ s11_0
  have s1_22 : Back α (pd 1 (tube α β (pd 2 (pd 2 (H))))) 0 n := back2_1 (r:=0) (n:=n) s11_2 s1_02
  have s_222 : Sharp α β (pd 2 (pd 2 (pd 2 (H)))) 0 n := back2_ (r:=0) (n:=n) s1_22 s_022
  have s12_ : Back α (pd 1 (pd 2 (tube α β (H)))) 1 (n+1) := front (r:=1) (n:=(n+1)) (partial_local 1 (partial_local 2 h)) (by omega)
  have s1_3 : Back α (pd 1 (tube α β (pd 3 (H)))) 1 (n+1) := back3_1 (r:=1) (n:=(n+1)) s12_ s1_0
  have s2_ : Back α (pd 2 (tube α β (H))) 3 (n+2) := front (r:=3) (n:=(n+2)) (partial_local 2 h) (by omega)
  have s_3 : Sharp α β (pd 3 (H)) 3 (n+2) := back3_ (r:=3) (n:=(n+2)) s2_ s_0
  have s_03 : Sharp α β (pd 0 (pd 3 (H))) 3 (n+1) := Sharp.down (n:=(n+1)) (r:=3) s_3 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3)) (by omega)
  have s_23 : Sharp α β (pd 2 (pd 3 (H))) 1 (n+1) := back2_ (r:=1) (n:=(n+1)) s1_3 s_03
  exact ⟨s_222,s_23⟩

end Triple
end Pine71.Contact
end
end TripleEdge
end UnitSlateord9_23

section UnitSlateord9_21
-- TripleKill

set_option autoImplicit false

section TripleKill
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency true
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem three_extract (h : lineX α^m ∣ tube α β H) (hm : n+1 ≤ m) (hn : n+3≤14)
    (ho : Raw.index H ≤ 6) (hz : crest H=0) :
    lineX α ∣ tube α β (iter 0 (n+1) (pd 3 (pd 3 H))) := by
  obtain ⟨ha,hb⟩ := edge h hm hn ho
  have h₂ : Raw.index (pd 2 H) ≤ 4 := index_lo 2 ho
  have h₂₂ : Raw.index (pd 2 (pd 2 H)) ≤ 2 := index_lo 2 h₂
  have h₂₂₂ : Raw.index (pd 2 (pd 2 (pd 2 H))) ≤ 0 := index_lo 2 h₂₂
  have h₃ : Raw.index (pd 3 H) ≤ 3 := index_lo 3 ho
  have h₂₃ : Raw.index (pd 2 (pd 3 H)) ≤ 1 := index_lo 2 h₃
  have ea : lineX α ∣ tube α β (iter 0 n (pd 2 (pd 2 (pd 2 H)))) := by
    simpa only [Nat.sub_zero,iter_zero] using
      (at_top h₂₂₂ (show n≤14 by omega) (Nat.zero_le n)).mp (ha n le_rfl)
  have eb : lineX α ∣ tube α β (iter 0 n (pd 1 (pd 2 (pd 3 H)))) := by
    have he := (at_top h₂₃ (show n+1≤14 by omega) (show 1≤n+1 by omega)).mp (hb _ le_rfl)
    rw [Nat.add_sub_cancel] at he
    exact he
  rw [crest,neg_eq_zero] at hz
  have eq := congrArg (fun P : Form k => tube α β (iter 0 n P)) hz
  have hf (p : ℕ) (F : Form k) : iter 0 n ((p:Form k)*F) = (p:Form k)*iter 0 n F := by
    simpa only [map_natCast] using iter_factor 0 n (p : Polynomial k) F
  have hzero : iter 0 n (0:Form k)=0 := by
    simpa only [Nat.cast_zero,zero_mul] using hf 0 H
  rw [iter_plus,iter_plus,←Nat.cast_ofNat (n:=8),←Nat.cast_ofNat (n:=72),
    ←Nat.cast_ofNat (n:=108),hf,hf,hf,hzero,map_add,map_add,map_mul,map_mul,map_mul,
    map_natCast,map_natCast,map_natCast,map_zero] at eq
  rw [iter_next]
  apply strip_unit (small_unit (n:=108) (by decide) (by decide))
  rw [eq_neg_of_add_eq_zero_right eq]
  exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_right ea _) (dvd_mul_of_dvd_right eb _))

theorem triple_extract (h : lineX α^m ∣ tube α β H) (hm : n≤m) (hm₃ : 3≤m)
    (hn : n+2≤14) (ho : Raw.index H ≤ 6) (hz : crest H=0) :
    lineX α ∣ tube α β (iter 0 n (pd 3 (pd 3 H))) := by
  cases n with
  | zero =>
    rw [iter_zero]
    exact dvd_trans (dvd_pow_self _ (show m-1-1≠0 by omega)) (partial_drop (partial_drop h))
  | succ n => exact three_extract h hm hn ho hz

end Triple
end Pine71.Contact
end
end TripleKill

section TripleLift
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem degree_step (i : Coord) (h : F.totalDegree ≤ n) :
    (pd i F).totalDegree ≤ n-1 := by
  rw [←weightedTotalDegree_one] at h ⊢
  exact (weightedTotalDegree_pderiv_le_sub 1 i F).trans (Nat.sub_le_sub_right h 1)

theorem erase_positive (hr : Raw.index F ≤ 0) (hd : F.totalDegree ≤ 14)
    (hp : lineX α^m ∣ pd 0 F) :
    lineX α^m ∣ F - cc (F.coeff 0) := by
  apply line_coeff.mpr
  intro x
  rw [coeff_sub]
  by_cases hx : x=0
  · simp [hx]
  rw [coeff_C,if_neg (Ne.symm hx),sub_zero]
  by_cases he : x ∈ F.support
  · have hw : Contact.ord x ≤ 0 := le_trans (Finset.le_sup (f:=Finsupp.weight Fin.val) he) hr
    rw [Contact.ord_eq] at hw
    have h₀ : 0 < x 0 := by
      by_contra h
      apply hx
      ext i
      fin_cases i <;> simp <;> omega
    have hm := (le_degreeOf_of_mem_support 0 he).trans ((degreeOf_le_totalDegree F 0).trans hd)
    obtain ⟨y,rfl⟩ := lower_term h₀
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hm
    have hu : IsUnit ((y 0:Polynomial k)+1) := by
      have hh : ((y 0+1:ℕ):k)≠0 :=
        (CharP.cast_eq_zero_iff k 2130706433 (y 0+1)).not.mpr
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simpa only [map_natCast,Nat.cast_add_one,map_add,map_one] using (isUnit_iff_ne_zero.mpr hh).map Polynomial.C
    have hdv := line_coeff.mp hp y
    rw [coeff_pderiv] at hdv
    obtain ⟨a,ha⟩ := hu.exists_right_inv
    have ht := dvd_mul_of_dvd_left hdv a
    rwa [mul_assoc,ha,mul_one] at ht
  rw [notMem_support_iff.mp he]
  exact dvd_zero _

theorem lift_dvd (hr : Raw.index F ≤ 0) (hd : F.totalDegree ≤ n) (hn : n≤14)
    (hp : ∀ j≤n,lineX α^m ∣ tube α β (iter 0 j F)) : lineX α^m ∣ F := by
  induction n generalizing F with
  | zero =>
    rw [totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hd)] at hp ⊢
    have hv := hp 0 (Nat.zero_le _)
    rw [iter_zero,algHom_C,algebraMap_eq] at hv
    exact hv
  | succ n ih =>
    have hp' (j : ℕ) (hj : j≤n) : lineX α^m ∣ tube α β (iter 0 j (pd 0 F)) := by
      rw [←iter_next]
      exact hp (j+1) (by omega)
    have hr' : Raw.index (pd 0 F) ≤ 0 := index_lo 0 hr
    have hd' : (pd 0 F).totalDegree ≤ n := degree_step 0 hd
    have ht := ih hr' hd' (by omega) hp'
    have hu := erase_positive hr (hd.trans hn) ht
    have hv := carries (tube α β) hu
    rw [map_sub,algHom_C,algebraMap_eq] at hv
    have hc := (dvd_sub_right (hp 0 (Nat.zero_le _))).mp hv
    exact (dvd_sub_left hc).mp hu

theorem crest_flat (h : lineX α^m ∣ tube α β H) (hm : n≤m) (hm₃ : 3≤m)
    (hn : n+2≤14) (ho : Raw.index H ≤ 6) (hz : crest H=0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ n) :
    lineX α ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  rw [←pow_one (lineX α)]
  apply lift_dvd (β:=β) hr hd (by omega)
  intro j hj
  rw [pow_one]
  exact triple_extract h (hj.trans hm) hm₃ (by omega) ho hz

end Triple
end Pine71.Contact
end
end TripleLift
end UnitSlateord9_21

section UnitSlateord9_3
-- TripleTwice

set_option autoImplicit false

section TripleTwice
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


def term (α β : k) (H : Form k) (n r : ℕ) :=
  (n.choose r : Form k) * tube α β (iter 0 (n-r) (iter 1 r H))

def pair (α β : k) (H : Form k) (n : ℕ) : ℕ → Form k
  | 0 => term α β H n 0
  | r+1 => term α β H n (r+1) + lineX α * term α β H n r

theorem term_base :
    term α β (pd 0 H) n 0 = term α β H (n+1) 0 := by
  simp only [term,Nat.sub_zero,iter_zero,Nat.choose_zero_right,iter_next 0 n H]

theorem term_step :
    term α β (pd 0 H) n (r+1) + term α β (pd 1 H) n r =
      term α β H (n+1) (r+1) := by
  rw [term,term,term,iter_pd 1 0,←iter_next 0,←iter_next 1 r H,
    Nat.choose_succ_succ,Nat.cast_add,Nat.succ_sub_succ_eq_sub]
  by_cases hl : r<n
  · rw [show n-(r+1)+1 = n-r by omega]
    ring
  rw [Nat.choose_eq_zero_of_lt (show n<r+1 by omega),Nat.cast_zero]
  ring

theorem pair_step :
    pair α β (pd 0 H) n (r+1) + pair α β (pd 1 H) n r =
      pair α β H (n+1) (r+1) := by
  cases r with
  | zero => rw [pair,pair,pair,←term_step,term_base];ring
  | succ r =>
    rw [pair,pair,pair,←term_step,←term_step]
    ring

theorem iter_null (n : ℕ) : iter 0 n (0:Form k)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter_more,ih,map_zero]

theorem twice (n r : ℕ) (H : Form k) (ho : Raw.index H ≤ r) :
    ∃ B : Form k, lineX α^r * iter 0 n (tube α β H) =
      lineX α^n * (pair α β H n r + lineX α^2 * B) := by
  induction n generalizing r H with
  | zero =>
    cases r with
    | zero => exact ⟨0,by simp [pair,term]⟩
    | succ r =>
      cases r with
      | zero => exact ⟨0,by simp [pair,term]⟩
      | succ r =>
        refine ⟨lineX α^r * tube α β H,?_⟩
        simp [pair,term,Nat.choose_eq_zero_of_lt,pow_succ]
        ring
  | succ n ih =>
    have h0 : Raw.index (pd 0 H) ≤ r := index_lo 0 ho
    rw [iter_jet]
    cases r with
    | zero =>
      have h1 : pd 1 H = 0 := gone (show Raw.index H < (1:Coord).val by exact lt_of_le_of_lt ho (by decide))
      obtain ⟨B,hB⟩ := ih 0 _ h0
      refine ⟨B,?_⟩
      simp only [h1,map_zero,iter_null,pow_zero,one_mul,add_zero,pair,term_base] at hB ⊢
      rw [hB,pow_succ' (lineX α) n,mul_assoc]
    | succ r =>
      have h1 : Raw.index (pd 1 H) ≤ r := (index_lo 1 ho).trans (by simp)
      obtain ⟨B,hB⟩ := ih (r+1) _ h0
      obtain ⟨C',hC⟩ := ih r _ h1
      refine ⟨B+C',?_⟩
      rw [mul_add,show lineX α^(r+1)*(lineX α * iter 0 n (tube α β (pd 0 H))) =
        lineX α * (lineX α^(r+1)*iter 0 n (tube α β (pd 0 H))) by ring,
        hB,pow_succ' (lineX α) r,mul_assoc,hC,←pair_step,pow_succ' (lineX α) n]
      ring

end Triple
end Pine71.Contact
end
end TripleTwice

section TripleMatrix
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


theorem iter_scalar (i : Coord) (j s : ℕ) [s.AtLeastTwo] (P : Form k) :
    iter i j (ofNat(s) * P) = ofNat(s) * iter i j P := by
  rw [←map_ofNat cc,iter_factor]
theorem iter_minus (i : Coord) (j : ℕ) (P : Form k) :
    iter i j (-P) = -iter i j P := by
  induction j with
  | zero => rfl
  | succ j ih => rw [iter_more,ih,map_neg,iter_more]
theorem iter_power (i : Coord) (j s : ℕ) (P : Form k) :
    iter i j (lineX α^s * P) = lineX α^s * iter i j P := by
  rw [lineX,←map_pow,iter_factor]

theorem iter_mtwo (i : Coord) (j : ℕ) (P : Form k) :
    iter i j ((-2) * P) = (-2) * iter i j P := by
  simpa only [map_neg,map_ofNat] using iter_factor i j (-2:Polynomial k) P
theorem shift20 : pd 2 (pd 0 F) = pd 0 (pd 2 F) := pderiv_comm ..
theorem shift30 : pd 3 (pd 0 F) = pd 0 (pd 3 F) := pderiv_comm ..
theorem shift32 : pd 3 (pd 2 F) = pd 2 (pd 3 F) := pderiv_comm ..

theorem clean_row (h : lineX α^(n+2) ∣ F)
    (e : F = lineX α^n * (G + lineX α^2 * H)) : lineX α^2 ∣ G := by
  rw [e,pow_add,mul_dvd_mul_iff_left (pow_ne_zero _ (lineX_ne _))] at h
  exact (dvd_add_left (dvd_mul_right _ _)).mp h

theorem rowbase (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+0+2 ≤ 6+m) : lineX α^2 ∣
      1 * pair α β (H) n 6 := by
  have hd : lineX α^(n+0+2) ∣ lineX α^6 * iter 0 n (tube α β H) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ h)
  obtain ⟨b,e⟩ := twice (α:=α) (β:=β) n 6 (H) ho
  apply clean_row (H:=1 * b) hd
  linear_combination 1 * lineX α^0 * e

theorem row1 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 5+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 + (-2) * pair α β (pd 2 (H)) n 4 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^5 * iter 0 n (pd 1 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b2,e2⟩ := twice (α:=α) (β:=β) n 4 (pd 2 (H)) ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))
  apply clean_row (H:=1 * b0 + (-2) * b2) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0 + (-2) * lineX α^1 * e2

theorem row2 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 4+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 + 6 * pair α β (pd 3 (H)) n 3 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^4 * iter 0 n (pd 2 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b3,e3⟩ := twice (α:=α) (β:=β) n 3 (pd 3 (H)) ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))
  apply clean_row (H:=1 * b0 + 6 * b3) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0 + 6 * lineX α^1 * e3

theorem row111 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+3+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6 + (-6) * pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4 + 12 * pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2 + (-8) * pair α β (pd 2 (pd 2 (pd 2 (H)))) n 0 := by
  have hd : lineX α^(n+3+2) ∣ lineX α^3 * iter 0 n (pd 1 (pd 1 (pd 1 (tube α β H)))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 1 h))))
  obtain ⟨b000,e000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b002,e002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b022,e022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  obtain ⟨b222,e222⟩ := twice (α:=α) (β:=β) n 0 (pd 2 (pd 2 (pd 2 (H)))) ((index_lo 2 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (2:Coord).val ≤ 0))
  apply clean_row (H:=1 * b000 + (-6) * b002 + 12 * b022 + (-8) * b222) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 3]
  linear_combination 1 * lineX α^3 * e000 + (-6) * lineX α^3 * e002 + 12 * lineX α^3 * e022 + (-8) * lineX α^3 * e222

theorem row12 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 6 * pair α β (pd 0 (pd 3 (H))) n 3 + (-2) * pair α β (pd 0 (pd 2 (H))) n 4 + (-12) * pair α β (pd 2 (pd 3 (H))) n 1 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^3 * iter 0 n (pd 1 (pd 2 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 2 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b23,e23⟩ := twice (α:=α) (β:=β) n 1 (pd 2 (pd 3 (H))) ((index_lo 2 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (2:Coord).val ≤ 1))
  apply clean_row (H:=1 * b00 + 6 * b03 + (-2) * b02 + (-12) * b23) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 6 * lineX α^2 * e03 + (-2) * lineX α^2 * e02 + (-12) * lineX α^2 * e23

theorem row3 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+1+2 ≤ 3+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (H)) n 6 := by
  have hd : lineX α^(n+1+2) ∣ lineX α^3 * iter 0 n (pd 3 (tube α β H)) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 3 h))
  obtain ⟨b0,e0⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (H)) ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))
  apply clean_row (H:=1 * b0) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 1]
  linear_combination 1 * lineX α^1 * e0

theorem row112 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+3+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (pd 0 (H)))) n 6 + 6 * pair α β (pd 0 (pd 0 (pd 3 (H)))) n 3 + (-4) * pair α β (pd 0 (pd 0 (pd 2 (H)))) n 4 + (-24) * pair α β (pd 0 (pd 2 (pd 3 (H)))) n 1 + 4 * pair α β (pd 0 (pd 2 (pd 2 (H)))) n 2 := by
  have hd : lineX α^(n+3+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 1 (pd 2 (tube α β H)))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 1 (partial_local 2 h))))
  obtain ⟨b000,e000⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (pd 0 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b003,e003⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 0 (pd 3 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b002,e002⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 0 (pd 2 (H)))) ((index_lo 0 ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  obtain ⟨b023,e023⟩ := twice (α:=α) (β:=β) n 1 (pd 0 (pd 2 (pd 3 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (2:Coord).val ≤ 1))).trans (by decide : 1 - (0:Coord).val ≤ 1))
  obtain ⟨b022,e022⟩ := twice (α:=α) (β:=β) n 2 (pd 0 (pd 2 (pd 2 (H)))) ((index_lo 0 ((index_lo 2 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (2:Coord).val ≤ 2))).trans (by decide : 2 - (0:Coord).val ≤ 2))
  apply clean_row (H:=1 * b000 + 6 * b003 + (-4) * b002 + (-24) * b023 + 4 * b022) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 3]
  linear_combination 1 * lineX α^3 * e000 + 6 * lineX α^3 * e003 + (-4) * lineX α^3 * e002 + (-24) * lineX α^3 * e023 + 4 * lineX α^3 * e022

theorem row22 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 12 * pair α β (pd 0 (pd 3 (H))) n 3 + 36 * pair α β (pd 3 (pd 3 (H))) n 0 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^2 * iter 0 n (pd 2 (pd 2 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 (partial_local 2 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  obtain ⟨b33,e33⟩ := twice (α:=α) (β:=β) n 0 (pd 3 (pd 3 (H))) ((index_lo 3 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (3:Coord).val ≤ 0))
  apply clean_row (H:=1 * b00 + 12 * b03 + 36 * b33) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 12 * lineX α^2 * e03 + 36 * lineX α^2 * e33

theorem row13 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 2+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + (-2) * pair α β (pd 0 (pd 2 (H))) n 4 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^2 * iter 0 n (pd 1 (pd 3 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 1 (partial_local 3 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b02,e02⟩ := twice (α:=α) (β:=β) n 4 (pd 0 (pd 2 (H))) ((index_lo 0 ((index_lo 2 ho).trans (by decide : 6 - (2:Coord).val ≤ 4))).trans (by decide : 4 - (0:Coord).val ≤ 4))
  apply clean_row (H:=1 * b00 + (-2) * b02) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + (-2) * lineX α^2 * e02

theorem row23 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hM : n+2+2 ≤ 1+m) : lineX α^2 ∣
      1 * pair α β (pd 0 (pd 0 (H))) n 6 + 6 * pair α β (pd 0 (pd 3 (H))) n 3 := by
  have hd : lineX α^(n+2+2) ∣ lineX α^1 * iter 0 n (pd 2 (pd 3 (tube α β H))) := by
    apply dvd_trans (pow_dvd_pow _ hM)
    rw [pow_add]
    exact mul_dvd_mul (dvd_refl _) (iter_clean _ _ (partial_local 2 (partial_local 3 h)))
  obtain ⟨b00,e00⟩ := twice (α:=α) (β:=β) n 6 (pd 0 (pd 0 (H))) ((index_lo 0 ((index_lo 0 ho).trans (by decide : 6 - (0:Coord).val ≤ 6))).trans (by decide : 6 - (0:Coord).val ≤ 6))
  obtain ⟨b03,e03⟩ := twice (α:=α) (β:=β) n 3 (pd 0 (pd 3 (H))) ((index_lo 0 ((index_lo 3 ho).trans (by decide : 6 - (3:Coord).val ≤ 3))).trans (by decide : 3 - (0:Coord).val ≤ 3))
  apply clean_row (H:=1 * b00 + 6 * b03) hd
  simp only [jet1,jet2,jet3,pderiv_mul,lp,l1,numeral,map_add,map_neg,neg_zero,
    zero_mul,zero_add,add_zero,mul_zero,iter_mtwo,iter_power,iter_scalar,iter_plus,iter_minus,
    shift20,shift30,shift32,zero3 2 2 3 ho (by decide),map_zero,iter_null]
  rw [pow_add (lineX α) n 2]
  linear_combination 1 * lineX α^2 * e00 + 6 * lineX α^2 * e03


end Triple
end Pine71.Contact
end
end TripleMatrix
end UnitSlateord9_3

section UnitSlateord9_25
-- TripleToll

set_option autoImplicit false

section TripleToll
set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]
theorem iter_one (i : Coord) (F : Form k) : iter i 1 F = pd i F := rfl

theorem twice8 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m)  :
    lineX α^2 ∣ tube α β (iter 0 6 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=8) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=7) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=6) ho h (by omega)
  obtain ⟨b23,e23⟩ := row23 (n:=6) ho h (by omega)
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one,show Nat.choose 6 0=1 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e3 e22 e23
  apply strip_unit (small_unit (n:=1008) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨(-3) * b + 16 * b3 + 28 * b22 + (-56) * b23,?_⟩
  linear_combination (-3) * e + 16 * e3 + 28 * e22 + (-56) * e23

theorem twice9 (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hm : 9 ≤ m) (hz : crest H = 0) :
    lineX α^2 ∣ tube α β (iter 0 7 (pd 3 (pd 3 H))) := by
  obtain ⟨b,e⟩ := rowbase (n:=9) ho h (by omega)
  obtain ⟨b1,e1⟩ := row1 (n:=8) ho h (by omega)
  obtain ⟨b2,e2⟩ := row2 (n:=8) ho h (by omega)
  obtain ⟨b111,e111⟩ := row111 (n:=6) ho h (by omega)
  obtain ⟨b12,e12⟩ := row12 (n:=7) ho h (by omega)
  obtain ⟨b3,e3⟩ := row3 (n:=8) ho h (by omega)
  obtain ⟨b112,e112⟩ := row112 (n:=6) ho h (by omega)
  obtain ⟨b22,e22⟩ := row22 (n:=7) ho h (by omega)
  obtain ⟨b13,e13⟩ := row13 (n:=7) ho h (by omega)

  rw [crest,neg_eq_zero] at hz
  have ecrest := congrArg (fun P : Form k => tube α β (iter 0 6 P)) hz
  simp only [iter_plus,iter_scalar,iter_null,map_zero,map_add,map_mul,map_ofNat,←iter_next 0,
    Nat.reduceAdd] at ecrest
  simp only [pair,term,Nat.reduceSub,iter_pd 1 0,←iter_next 0,Nat.reduceAdd,iter_zero,
    iter_one,show Nat.choose 6 1=6 by decide,
    show Nat.choose 6 2=15 by decide,
    show Nat.choose 6 3=20 by decide,
    show Nat.choose 6 4=15 by decide,
    show Nat.choose 6 5=6 by decide,
    show Nat.choose 6 6=1 by decide,
    show Nat.choose 7 1=7 by decide,
    show Nat.choose 7 2=21 by decide,
    show Nat.choose 7 3=35 by decide,
    show Nat.choose 7 4=35 by decide,
    show Nat.choose 7 5=21 by decide,
    show Nat.choose 7 6=7 by decide,
    show Nat.choose 8 2=28 by decide,
    show Nat.choose 8 3=56 by decide,
    show Nat.choose 8 4=70 by decide,
    show Nat.choose 8 5=56 by decide,
    show Nat.choose 8 6=28 by decide,
    show Nat.choose 9 5=126 by decide,
    show Nat.choose 9 6=84 by decide,Nat.choose_zero_right,Nat.cast_ofNat,Nat.cast_one] at e e1 e2 e111 e12 e3 e112 e22 e13
  apply strip_unit (small_unit (n:=6480) (by decide) (by decide))
  rw [Nat.cast_ofNat]
  refine ⟨20 * b + (-90) * b1 + (-135) * b2 + 84 * b111 + 504 * b12 + 117 * b3 + (-252) * b112 + (-72) * b22 + (-216) * b13,?_⟩
  linear_combination 20 * e + (-90) * e1 + (-135) * e2 + 84 * e111 + 504 * e12 + 117 * e3 + (-252) * e112 + (-72) * e22 + (-216) * e13 + 84 * ecrest

end Triple
end Pine71.Contact
end
end TripleToll

section TripleDouble
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]

theorem twice_low (hr : Raw.index F ≤ 0)
    (h : lineX α^m ∣ tube α β F) (hm : n+2≤m) :
    lineX α^2 ∣ tube α β (iter 0 n F) := by
  obtain ⟨B,hB⟩ := twice (α:=α) (β:=β) n 0 F hr
  simp only [pow_zero,one_mul,pair,term,Nat.choose_zero_right,Nat.cast_one,
    Nat.sub_zero,iter_zero] at hB
  exact clean_row (dvd_trans (pow_dvd_pow _ hm) (iter_clean _ _ h)) hB

/-- Double vanishing at every point of order at least nine. -/
theorem crest_twice (h : lineX α^m ∣ tube α β H) (hm : 9 ≤ m)
    (ho : Raw.index H ≤ 6) (hz : crest H = 0)
    (hd : (pd 3 (pd 3 H)).totalDegree ≤ 7) :
    lineX α^2 ∣ pd 3 (pd 3 H) := by
  have hr : Raw.index (pd 3 (pd 3 H)) ≤ 0 := index_lo 3 (index_lo 3 ho)
  refine lift_dvd (β:=β) hr hd (by decide) ?_
  intro j hj
  by_cases hj₁ : j=7
  · rw [hj₁]
    exact twice9 ho h hm hz
  by_cases hj₂ : j=6
  · rw [hj₂]
    exact twice8 ho h hm
  exact twice_low hr (partial_drop (partial_drop h)) (by omega)

end Triple
end Pine71.Contact
end
end TripleDouble
end UnitSlateord9_25

section UnitSlateord9_16
-- TripleCap

set_option autoImplicit false

section TripleCap
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]
open Pine71.Bevel

theorem two_rows (ho : Raw.index H ≤ 6) (h : lineX α^m ∣ tube α β H)
    (hj : j≤5) (hm : j+5 ≤ m) :
    lineX α^2 ∣ tube α β (iter 0 j (iter 1 6 H)) := by
  obtain ⟨B,hB⟩ := rowbase (n:=j+6) ho h (by omega)
  obtain ⟨G,hG⟩ := row3 (n:=j+5) ho h (by omega)
  interval_cases j
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
      show Nat.choose 5 6=0 by decide,show Nat.choose 5 5=1 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG ⊢
    apply strip_unit (small_unit (n:=1) (by decide) (by decide))
    refine ⟨1*B - 6*G,?_⟩
    linear_combination 1 * hB - 6 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
      show Nat.choose 6 6=1 by decide,show Nat.choose 6 5=6 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=7) (by decide) (by decide))
    refine ⟨2*B - 7*G,?_⟩
    linear_combination 2 * hB - 7 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
      show Nat.choose 7 6=7 by decide,show Nat.choose 7 5=21 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=28) (by decide) (by decide))
    refine ⟨3*B - 8*G,?_⟩
    linear_combination 3 * hB - 8 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
      show Nat.choose 8 6=28 by decide,show Nat.choose 8 5=56 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=84) (by decide) (by decide))
    refine ⟨4*B - 9*G,?_⟩
    linear_combination 4 * hB - 9 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
      show Nat.choose 9 6=84 by decide,show Nat.choose 9 5=126 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=42) (by decide) (by decide))
    refine ⟨1*B - 2*G,?_⟩
    linear_combination 1 * hB - 2 * hG
  · simp only [pair,term,Nat.reduceAdd,Nat.reduceSub,iter_pd 1 0,←iter_next 0,iter_zero,
      show Nat.choose 11 6=462 by decide,show Nat.choose 11 5=462 by decide,
      show Nat.choose 10 6=210 by decide,show Nat.choose 10 5=252 by decide,
      Nat.cast_zero,Nat.cast_ofNat,Nat.cast_one,zero_mul,one_mul] at hB hG
    apply strip_unit (small_unit (n:=462) (by decide) (by decide))
    refine ⟨6*B - 11*G,?_⟩
    linear_combination 6 * hB - 11 * hG

theorem six_shape (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) :
    Raw.index (iter 1 6 H) ≤ 0 ∧ (iter 1 6 H).totalDegree ≤ n := by
  have hw (j : ℕ) :
      Raw.index (iter 1 j H) ≤ 6-j ∧ topSlope (iter 1 j H) ≤ n+12-2*j := by
    induction j with
    | zero => simpa only [iter_zero,mul_zero,Nat.sub_zero] using And.intro ho hs
    | succ j ih =>
      rw [iter_more]
      have he := (weightedTotalDegree_pderiv_le_sub slope 1 (iter 1 j H)).trans
        (Nat.sub_le_sub_right ih.2 _)
      rw [show slope 1=2 by decide] at he
      constructor
      · exact (index_lo 1 ih.1).trans (by simp; omega)
      · exact he.trans (by omega)
  exact ⟨(hw 6).1,(slope_range _).1.trans ((hw 6).2.trans (by omega))⟩

theorem six_coord (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) (hn : n≤5)
    (h : lineX α^m ∣ tube α β H) (hm : n+5≤m) : lineX α^2 ∣ iter 1 6 H := by
  obtain ⟨hi,hd⟩ := six_shape ho hs
  exact lift_dvd (β:=β) hi hd (by omega)
    (fun j hj => two_rows ho h (by omega) (by omega))

end Triple
end Pine71.Contact
end
end TripleCap

section TripleGran
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable [CharP k 2130706433]
open Pine71.Bevel

theorem iter_coeff_div (i : Coord) (hh : y i + n < 2130706433)
    (h : localX α^m ∣ (iter i n H).coeff y) :
    localX α^m ∣ H.coeff (y + Finsupp.single i n) := by
  induction n generalizing H with
  | zero => simpa only [iter_zero,Finsupp.single_zero,add_zero] using h
  | succ n ih =>
    rw [iter_next] at h
    have he := ih (by omega) h
    rw [coeff_pderiv,Finsupp.add_apply,Finsupp.single_eq_same,add_assoc,
      ←Finsupp.single_add] at he
    have hu : IsUnit (((y i + n:ℕ):Polynomial k)+1) := by
      have hv : ((y i+n+1:ℕ):k)≠0 := (CharP.cast_eq_zero_iff k 2130706433 _).not.mpr
        (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))
      simpa only [map_natCast,Nat.cast_add_one,map_add,map_one] using
        (isUnit_iff_ne_zero.mpr hv).map Polynomial.C
    obtain ⟨a,ha⟩ := hu.exists_right_inv
    have ht := dvd_mul_of_dvd_left he a
    rwa [mul_assoc,ha,mul_one] at ht

theorem six_coeff (ho : Raw.index H ≤ 6) (hs : topSlope H ≤ n+12) (hn : n≤5)
    (h : lineX α^m ∣ tube α β H) (hm : n+5≤m) (hx : x 1 = 6) :
    localX α^2 ∣ H.coeff x := by
  have he := six_coord ho hs hn h hm
  have hx' : Finsupp.single (1:Coord) 6 ≤ x := Finsupp.single_le_iff.mpr hx.ge
  let y := x - Finsupp.single 1 6
  have hy : y + Finsupp.single 1 6 = x := tsub_add_cancel_of_le hx'
  have h₆ : y 1 + 6 < 2130706433 := by
    have hv := congrArg (fun z : Shape => z 1) hy
    simp only [Finsupp.add_apply,Finsupp.single_eq_same] at hv
    omega
  exact hy ▸ iter_coeff_div 1 h₆ (line_coeff.mp he y)

end Triple
end Pine71.Contact
end
end TripleGran

section TripleFour
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 16000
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

namespace Triple
local notation "pd" => MvPolynomial.pderiv


variable {ι : Type} {pin msg : ι → k} {μ : ι → ℕ}
variable [Fintype ι] [CharP k 2130706433]
open Pine71.Bevel

theorem slope_four (hi : Function.Injective pin) (hc : Fintype.card ι=262144)
    (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hb : H.totalDegree=b) (hu : Raw.index H=6) (hs : b+4 ≤ topSlope H)
    (hl : 8≤b) (hr : b≤13) (hm : b≤m+3) (d : ℕ) (hd : d≤262144) :
    262144 + d*(b-1) ≤ (∑ i,(m-μ i)) + altitude d H := by
  have hn : H ≠ 0 := by intro h;rw [h,totalDegree_zero] at hb;omega
  obtain ⟨x,hx,he⟩ := H.support.exists_mem_eq_sup (support_nonempty.mpr hn)
    (fun y => Finsupp.weight slope y)
  have ht : Finsupp.weight slope x = topSlope H := he.symm
  have ha : x.degree ≤ b := (le_totalDegree hx).trans hb.le
  have hw : ord x ≤ Raw.index H := Finset.le_sup (f:=fun x : Shape => ord x) hx
  have hz := ht
  rw [slope_eq,deg_eq] at hz
  have he' := deg_eq x
  rw [ord_eq] at hw
  by_cases hdeg : b-1 ≤ x.degree
  · exact (Nat.add_le_add_left (Nat.mul_le_mul_left d hdeg) _).trans
      (crest_bound hi hc hp hx ht (by omega : x 0 < m) _)
  have hx₁ : x 1 = 6 := by omega
  have ht' : topSlope H ≤ (b-8)+12 := by omega
  let v := fun i => if m ≤ μ i then 2 else if m-1 ≤ μ i then 1 else (0:ℕ)
  have hv : 2*262144 ≤ (∑ i,(m-μ i)) + ∑ i,v i := by
    have he : 2*262144 = ∑ _i : ι,(2:ℕ) := by simp [hc]
    rw [←sum_add_distrib,he]
    exact sum_le_sum (fun i _ => by unfold v;split_ifs <;> omega)
  have hh := roots_bound (J:=univ) (μ:=v) hi (mem_support_iff.mp hx) (fun i _ => by
    unfold v
    split
    · exact six_coeff hu.le ht' (by omega) (hp i).divides (by omega) hx₁
    split
    · rw [pow_one];exact peak_zero (hp i).divides hx ht (by omega)
    rw [pow_zero];exact one_dvd _)
  have hh' := Raw.ceiling d H x hx
  rw [show b-1=x.degree+1 by omega,mul_add,mul_one]
  omega

end Triple
end Pine71.Contact
end
end TripleFour
end UnitSlateord9_16
end PackP16Slateord9_17
end PartP16Slateord9_17

section PartP16Slateord9_5
set_option linter.all false
set_option Elab.async false

section PairNine
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
open Finset Banner Biv Contact Census Koala73.Geometry Koala73.Loom
open scoped Classical
variable {a b p q c d e i j k l m n r s t u v w x y : ℕ}


variable {z : ℕ}

structure Nine where
  f0 : ℕ
  f1 : ℕ
  f2 : ℕ
  f3 : ℕ
  f4 : ℕ
  f5 : ℕ
  f6 : ℕ
  f7 : ℕ
  f8 : ℕ

def Nine.cost (h : Nine) (a w b u i j : ℕ) :=
  (massFast a w - massFast (a-b) (w-u))*h.f8 -
    (partialMass a w b u (i/3)*(h.f1-h.f0) +
     partialMass a w b u (2*i/3)*(h.f2-h.f1) +
     partialMass a w b u i*(h.f3-h.f2) +
     partialMass a w b u (i+i/3)*(h.f4-h.f3) +
     partialMass a w b u (i+2*i/3)*(h.f5-h.f4) +
     partialMass a w b u j*(h.f6-h.f5) +
     partialMass a w b u (j+i/3)*(h.f7-h.f6) +
     partialMass a w b u (j+2*i/3)*(h.f8-h.f7))

def Nine.rowFee (h : Nine) (i j t : ℕ) :=
  if t ≤ (i/3) then h.f0 else
  if t ≤ (2*i/3) then h.f1 else
  if t ≤ i then h.f2 else
  if t ≤ (i+i/3) then h.f3 else
  if t ≤ (i+2*i/3) then h.f4 else
  if t ≤ j then h.f5 else
  if t ≤ (j+i/3) then h.f6 else
  if t ≤ (j+2*i/3) then h.f7 else h.f8

theorem Nine.price {h : Nine}
    (hf : ∀ t,(Banner.row (a-b) (w-u) q t).card ≤ (Banner.row a w 0 t).card)
    (ha : w≤a) (hr : w-u≤a-b) (hi : 4≤ i/3) (hj : i+2*i/3≤j) (hw : j+2*i/3+u≤w)
    (hq : 3≤q) (hu : q≤u) (hx : h.f0≤h.f1 ∧ h.f1≤h.f2 ∧ h.f2≤h.f3 ∧ h.f3≤h.f4 ∧ h.f4≤h.f5 ∧ h.f5≤h.f6 ∧ h.f6≤h.f7 ∧ h.f7≤h.f8) :
    (∑ t ∈ range (w+1),increment a w b u q t*h.rowFee i j t) ≤ h.cost a w b u i j := by
  let f := increment a w b u q
  have he (t : ℕ) : h.rowFee i j t + ((if t ≤ (i/3) then (h.f1-h.f0) else 0)+
      (if t ≤ (2*i/3) then (h.f2-h.f1) else 0)+
      (if t ≤ i then (h.f3-h.f2) else 0)+
      (if t ≤ (i+i/3) then (h.f4-h.f3) else 0)+
      (if t ≤ (i+2*i/3) then (h.f5-h.f4) else 0)+
      (if t ≤ j then (h.f6-h.f5) else 0)+
      (if t ≤ (j+i/3) then (h.f7-h.f6) else 0)+
      (if t ≤ (j+2*i/3) then (h.f8-h.f7) else 0)) = h.f8 := by
    unfold rowFee
    split_ifs <;> omega
  have ht := sum_congr (s₁:=range (w+1)) rfl (fun t _ => congrArg (f t * ·) (he t))
  simp only [mul_add,sum_add_distrib] at ht
  rw [piece_sum f (by omega : (i/3)≤w),
      piece_sum f (by omega : (2*i/3)≤w),
      piece_sum f (by omega : i≤w),
      piece_sum f (by omega : (i+i/3)≤w),
      piece_sum f (by omega : (i+2*i/3)≤w),
      piece_sum f (by omega : j≤w),
      piece_sum f (by omega : (j+i/3)≤w),
      piece_sum f (by omega : (j+2*i/3)≤w),←sum_mul] at ht
  have hfull := Nat.mul_le_mul_right h.f8 (inc_full hf ha hr hu (by omega))
  have h0 := Nat.mul_le_mul_right (h.f1-h.f0) (inc_part hf ha hr (by omega : 4 ≤ (i/3)) (by omega) hq)
  have h1 := Nat.mul_le_mul_right (h.f2-h.f1) (inc_part hf ha hr (by omega : 4 ≤ (2*i/3)) (by omega) hq)
  have h2 := Nat.mul_le_mul_right (h.f3-h.f2) (inc_part hf ha hr (by omega : 4 ≤ i) (by omega) hq)
  have h3 := Nat.mul_le_mul_right (h.f4-h.f3) (inc_part hf ha hr (by omega : 4 ≤ (i+i/3)) (by omega) hq)
  have h4 := Nat.mul_le_mul_right (h.f5-h.f4) (inc_part hf ha hr (by omega : 4 ≤ (i+2*i/3)) (by omega) hq)
  have h5 := Nat.mul_le_mul_right (h.f6-h.f5) (inc_part hf ha hr (by omega : 4 ≤ j) (by omega) hq)
  have h6 := Nat.mul_le_mul_right (h.f7-h.f6) (inc_part hf ha hr (by omega : 4 ≤ (j+i/3)) (by omega) hq)
  have h7 := Nat.mul_le_mul_right (h.f8-h.f7) (inc_part hf ha hr (by omega : 4 ≤ (j+2*i/3)) (by omega) hq)
  unfold cost
  unfold f at ht
  omega
end Pine71.Swell
end
end PairNine
section PairNineReject
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Swell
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

variable {u : ℕ}

def Nine.test (h : Nine) (b u a w l e p i j : ℕ) :=
  decide (admitted b u ∧ 0<e ∧ 4≤ i/3 ∧ i+2*i/3≤ j ∧ j+2*i/3+u≤w ∧ w≤a ∧ w-u≤a-b ∧
    b*a<2130706433 ∧ l<4000000 ∧ h.f0≤h.f1 ∧ h.f1≤h.f2 ∧ h.f2≤h.f3 ∧ h.f3≤h.f4 ∧ h.f4≤h.f5 ∧ h.f5≤h.f6 ∧ h.f6≤h.f7 ∧ h.f7≤h.f8) &&
  plainNodeTest b u a w l e p (u*(i/3)/6) h.f0 &&
  plainNodeTest b u a w l e p (u*(2*i/3)/6) h.f1 &&
  plainNodeTest b u a w l e p (u*i/6) h.f2 &&
  plainNodeTest b u a w l e p (u*(i+i/3)/6) h.f3 &&
  plainNodeTest b u a w l e p (u*(i+2*i/3)/6) h.f4 &&
  plainNodeTest b u a w l e p (u*j/6) h.f5 &&
  plainNodeTest b u a w l e p (u*(j+i/3)/6) h.f6 &&
  plainNodeTest b u a w l e p (u*(j+2*i/3)/6) h.f7 &&
  plainNodeTest b u a w l e p (u*w/6) h.f8

theorem Nine.node {o : Nine} (hp : o.test b u a w l e p i j=true)
    (hq : q≤u) (hn : n≤w) :
    ∃ k : ℕ, q*n<6*1*(k+1) ∧ plainOffer b u a w l e p k (o.rowFee i j n) := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,he,_,_,_,_,_,_,_,_⟩,hv0⟩,hv1⟩,hv2⟩,hv3⟩,hv4⟩,hv5⟩,hv6⟩,hv7⟩,hv8⟩ := hp
  have step (t : ℕ) (h : n≤t) : q*n<6*1*(u*t/6+1) := by
    have := Nat.mul_le_mul hq h
    omega
  unfold rowFee
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv0⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv1⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv2⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv3⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv4⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv5⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv6⟩
  split
  · rename_i h; exact ⟨_,step _ h,plainNode_sound he hv7⟩
  exact ⟨_,step _ hn,plainNode_sound he hv8⟩

theorem Nine.reject {o : Nine} (hh : Full family J H b u I₀) (g : Concrete k₀ family J)
    (hp : o.test b u a w l e p i j=true)
    (hn : 1000000*((p:ℚ)+4)<I₀.card)
    (he : ∀ z∈I₀,eval (J z) (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) (hroof : h∈Banner.roof φ l a w (n+1)) (hn' : n≤w)
    (hd : d≤1069) (hm : e≤m)
    (ht : ∀z∈I₀,∀ i' j' : ℕ,47234*j'+d*i'≤o.rowFee i j n → hazard u*j'≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i' (j'+1)) :
    h=0 := by
  by_contra h₀
  obtain ⟨k,hu,ho⟩ := node hp ((Banner.width_bound H).trans hh.index.le) hn'
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨had,hpos,_,_,_,_,_,hsmall,hbound,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := hp
  obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope hpos
  refine (hcost.plainToll had hbound hμ hk).not_gt
    (plain_select hh g hn had he hφ hf ρ h₀ hroof hsmall hbound hμ hk hτ hu ?_)
  intro z hz i' j' hij
  have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
  have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast (show d≤1069 by omega)
  have h₃ : κ*(μ*τ)<o.rowFee i j n+1 := hb.trans_lt (by linarith)
  have h₄ : hazard u*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr hm)
  obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
    h₂ hμ.le h₃ h₄ hij
  exact ht z hz i' j' h₅ h₆

end Pine71.Swell
end
end PairNineReject

section PairNineBound
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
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

variable {G : Form k} {η : I → ℕ} {V : Submodule k (Labels k)}

variable {o : Nine}

theorem Trace.nineStep [Module.Finite k V] (τ : Trace ρ fam D S)
    (h : Rich fam jets R H n) (g : Concrete k fam jets)
    (hn : ¬ toE H ∣ toE G)
    (hm : H.totalDegree≤a) (hw : Raw.index H≤w)
    (hc : Allows H.totalDegree (Raw.index H) G.totalDegree (Raw.index G) n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p i j=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ i))
    (hη : ∀ i,Precision (grid ρ i) (word ρ fam i) G (η i))
    (ha : Biv.allowed (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H+altitude (131071+D.natDegree) G) m e+D.natDegree*a)
    (hV : V ≤ archive (grid ρ) (word ρ fam) (fun i=>m-e*(μ i+η i)) H D
      (S.swap l) l a w (131071+D.natDegree) b) :
    ∃ U : Submodule k (Labels k), U≤V ∧ (finrank k V ≤
      (l+1)*o.cost a w H.totalDegree (Raw.index H) i j+finrank k U ∧
      ∀ P ∈ U,Polynomial.C H ∣ P) := by
  have ht' := ht
  simp only [Nine.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨had,he,hi,hj,hu,hA,hR,_,_,hx⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ht'
  have h8 : Raw.index H≤8 := by unfold admitted at had;omega
  have hf : toE G ∈ flat.frame E G.totalDegree (Raw.index G) := by
    rw [flat_mem,base_degree,base_index]
    exact ⟨le_rfl,le_rfl⟩
  have hv := visible_price h.full g.toSetup hf hn hc h.large
  let I₀ := visible (toE H) (toE G) jets (hits fam jets H)
  have hh : I₀.Nonempty := by
    apply card_pos.mp
    exact_mod_cast (show (0:ℚ)<I₀.card from lt_trans (by positivity) hv)
  have hs : I₀⊆hits fam jets H := (filter_subset _ _).trans (filter_subset _ _)
  have hh' := h.full.restrict hs hh
  have hr : ∀z ∈ I₀,eval (jets z) (pderiv 3 (toE H)) ≠0 :=
    fun z hz => (mem_filter.mp (mem_filter.mp hz).1).2
  obtain ⟨L,hL,hEL,ψ,hψ,hf⟩ := field h.full.prime
  have h₁ : (toE H).totalDegree ≤ a := (base_degree _).le.trans hm
  have h₂ : idx (toE H) ≤ w := (base_index _).le.trans hw
  have h₃ (t : ℕ) := roof_increment hψ h.full.prime.ne_zero h₁ h₂ l t
  have h₄ (t : ℕ) := (view_increment hψ h.full.prime.ne_zero h₁ h₂ t).2
  simp_rw [base_degree,base_index] at h₃ h₄
  have h₅ := Nine.price h₄ hA hR hi hj hu (Plane.partial_width h.full.derivative)
    ((width_bound _).trans h.full.index.le) hx
  have h₆ := hV.trans archive_le
  refine ⟨_,inf_le_left, Banner.stair (project_faithful hψ h.toAtom) h₆
    (roof_start ψ l a w) (roof_mono ψ l a w) (fun _ => roof_finite) (fun t _ => h₃ t)
    (fun P hP => project_cap ψ (physically_le (h₆ hP))) h₅ ?_⟩
  intro t ht' y hy hy'
  refine Nine.reject hh' g ht hv hr hψ hf ρ hy' ht' τ.short le_rfl ?_
  exact fun z hz i' j' h1 h2 => τ.stair h8 hμ hη hψ ha hb hV hy hz h1 h2
end Pine71.Swell
end
end PairNineBound


section UnitSlateord9_5
-- TwinProof

set_option autoImplicit false

section TwinProof
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace Pine71.Biv
open Finset Contact
variable {a b c d e f g h i j l m n p q r s t u v w A U M L δ r₁ : ℕ}

theorem BelowLine.mul (h : BelowLine p q a b c) (v : ℕ) :
    BelowLine p q (v*a) (v*b) (v*c) := by
  unfold BelowLine at *
  rw [mul_left_comm,mul_left_comm p,mul_left_comm q,←mul_add]
  exact Nat.mul_le_mul_left v h

def twinLeft (d L b u a w m e A U M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  262144*δ+p*columns (a-b) (w-u) (w-u) d (n-L)
    +p*(d*degBox a w)+q*(d*degBox A U)
    < p*(n*sizeBox a w)+q*((M*178305-r₁*L)*sizeBox A U)

theorem twinLeft.sound (hx : twinLeft d L b u a w m e A U M r₁ p q δ) :
    TwinGain d L b u a w m e A U M r₁ p q δ := by
  have hx' := hx.trans_le (Nat.add_le_add
    (Nat.mul_le_mul_left p (linear_lower a w d (limitAt d L m e)))
    (Nat.mul_le_mul_left q (linear_lower A U d (M*178305-r₁*L))))
  rw [mul_add,mul_add q] at hx'
  unfold TwinGain
  dsimp only
  omega

theorem twinInterpolation (h₁ : twinLeft d i b u a w m e A U M r₁ p q δ)
    (h₂ : twinLeft d l b u a w m e A U M r₁ p q δ) (h₃ : Biv.allowed d l m e)
    (hf : r₁*l≤M*178305) (hi : i≤j) (hl : j≤l) :
    TwinGain d j b u a w m e A U M r₁ p q δ := by
  obtain ⟨r,s,hr,hg⟩ := weights hi hl
  have ha := h₃.mono (hi.trans hl)
  have hb := h₃.mono hl
  have hx := hg.limits (OnLine.fixed r s d) ha hb h₃
  have he := hx.sub hg ha.limit hb.limit h₃.limit
  have hy := (OnLine.fixed r s _).sub (hg.scale r₁)
    ((Nat.mul_le_mul_left r₁ (hi.trans hl)).trans hf) ((Nat.mul_le_mul_left r₁ hl).trans hf) hf
  have hc := ((((OnLine.fixed r s (262144*δ)).below.add
    ((he.columns (a-b) (w-u) d).mul p)).add
    (OnLine.fixed r s (p*(d*degBox a w))).below).add
    (OnLine.fixed r s (q*(d*degBox A U))).below)
  have hd := ((hx.right (sizeBox a w)).scale p).add ((hy.right (sizeBox A U)).scale q)
  exact twinLeft.sound (hc.strict hd hr h₁ h₂)

def twinEnd (d L b u a w m e A U M r₁ p q δ : ℕ) :=
  let n := limitAt d L m e
  decide (0<d ∧ w≤a ∧ w-u≤a-b ∧ U≤A ∧ d*(w-u)≤n-L ∧
    262144*δ+p*columnsFast (a-b) (w-u) d (n-L)
      +p*(d*degFast a w)+q*(d*degFast A U)
      < p*(n*massFast a w)+q*((M*178305-r₁*L)*massFast A U))

theorem twinEnd.sound (h₀ : twinEnd d L b u a w m e A U M r₁ p q δ=true) :
    twinLeft d L b u a w m e A U M r₁ p q δ := by
  simp only [twinEnd,decide_eq_true_eq] at h₀
  obtain ⟨hd,ha,ht,hU,hw,he⟩ := h₀
  unfold twinLeft
  dsimp only
  rw [columns_fast hd ht hw,deg_fast ha,mass_fast ha,deg_fast hU,mass_fast hU]
  exact he

def twinMeterTest (b u a w m e A U M r₁ p q δ : ℕ) :=
  decide (b≤a ∧ u≤w ∧ w≤a ∧ w-u≤a-b ∧ U≤A) &&
    hot (a-b) (w-u) m &&
    Tests.check (fun j => decide (p*costFast a w (m-e*j)+q*costFast A U (M-r₁*j) ≤
      δ+p*costFast (a-b) (w-u) (m-(e+1)*j))) (b+u+1)

theorem twinMeterTest.sound (h : twinMeterTest b u a w m e A U M r₁ p q δ=true) :
    TwinMeter b u a w m e A U M r₁ p q δ := by
  simp only [twinMeterTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hb,hu,hw,ht,hU⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hot_sound ht hg,fun j h => ?_⟩
  unfold shortCost
  rw [cost_fast hw,cost_fast ht,cost_fast hU]
  exact of_decide_eq_true (Tests.checked hj (Nat.lt_succ_of_le h))

structure TwinStep where
  high : ℕ
  degree : ℕ
  width : ℕ
  depth : ℕ
  charge : ℕ
  cover : ℕ
  copies : ℕ
  first : ℕ
  second : ℕ
  bill : ℕ

def TwinStep.test (b u n A U i : ℕ) (x : TwinStep) :=
  let d := 132140
  let a := x.degree
  let w := x.width
  let m := x.depth
  let e := x.charge
  let j := x.high
  let M := x.cover
  let r₁ := x.copies
  let p := x.first
  let q := x.second
  let δ := x.bill
  decide (e*(j+178305-d)+j ≤ m*178305 ∧ 0<r₁ ∧ r₁*j≤M*178305 ∧ M≤219 ∧
    Tests.Below b u (a+b) (w+u) n) &&
    twinEnd d i b u a w m e A U M r₁ p q δ &&
    twinEnd d j b u a w m e A U M r₁ p q δ && twinMeterTest b u a w m e A U M r₁ p q δ

theorem TwinStep.sound {x : TwinStep} (h : x.test b u n A U i=true)
    (hi : i≤L) (hl : L≤x.high) : TwinUsable L b u n A U := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨he,hr,hf,hm,hb⟩,h₁⟩,h₂⟩,hc⟩ := h
  exact ⟨_,_,_,_,_,_,_,_,_,hr,twinMeterTest.sound hc,
    twinInterpolation (twinEnd.sound h₁) (twinEnd.sound h₂) ⟨by decide,he⟩ hf hi hl,hb,hm⟩

def twinSchedule (b u n A U : ℕ) : ℕ → List TwinStep → Bool
  | i,[] => decide ((b+u)*178305 < i)
  | i,x::xs => x.test b u n A U i && twinSchedule b u n A U (x.high+1) xs

theorem twinSchedule.sound {xs : List TwinStep} (h : twinSchedule b u n A U i xs=true)
    (hi : i≤L) (hl : L≤(b+u)*178305) : TwinUsable L b u n A U := by
  induction xs generalizing i with
  | nil =>
    rw [twinSchedule,decide_eq_true_eq] at h
    omega
  | cons x xs ih =>
    rw [twinSchedule,Bool.and_eq_true] at h
    by_cases hx : L≤x.high
    · exact x.sound h.1 hi hx
    exact ih h.2 (by omega)

def twinTest (b u n A U : ℕ) (xs : List TwinStep) :=
  decide ((A+b≤295 ∧ U+u≤128) ∧ Tests.Below b u (295+b) (128+u) n) &&
    twinSchedule b u n A U (132140*b) xs

theorem twinTest.sound {xs : List TwinStep} (h : twinTest b u n A U xs=true) :
    TwinPlan b u n A U := by
  rw [twinTest,Bool.and_eq_true,decide_eq_true_eq] at h
  exact RawTwin.plan ⟨h.1.1,h.1.2,fun _ hi hl => twinSchedule.sound h.2 hi hl⟩

end Pine71.Biv
end
end TwinProof
end UnitSlateord9_5

section UnitSwellTwin
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 18000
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
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

open Banner Biv Swell
variable {μ : ι → ℕ} {D : Polynomial k} {S : Axis k} {δ₀ : ℕ}

theorem reserve_total (d n : ℕ) :
    columns a w w d n ≤ (∑ i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
      finrank k (reserve pin msg (fun i => m-e*μ i) H a w d n) := by
  let f (i : ι) := modTest H (pin i) (msg i) (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let T (i : ι) := Image (pin i) (m-e*μ i) ⧸ shadow H (pin i) (msg i)
    (a-H.totalDegree) (w-Raw.index H) (m-e*μ i)
  let _ : ∀ i,AddCommGroup (T i) := fun i => by unfold T;infer_instance
  let _ : ∀ i,Module k (T i) := fun i => by unfold T;infer_instance
  have ht := simultaneous (V:=physical k a w w d n)
    (W:=reserve pin msg (fun i => m-e*μ i) H a w d n) (P:=T) f (by
      intro F hF hh
      refine in_reserve.mpr ⟨hF,fun i => ?_⟩
      obtain ⟨G,_,hg⟩ := modTest_zero.mp (hh i)
      exact ⟨G,hg⟩)
  rw [physical_dim] at ht
  exact ht

theorem hybrid_rank (hm : TwinMeter H.totalDegree (Raw.index H) a w m e A U M r p q δ)
    (hh : Atom R H) (hp : ∀ i,Precision (pin i) (msg i) H (μ i))
    (hc : Fintype.card ι=262144) (d n : ℕ) :
    p*(∑ i,leftRank H a w d n (m-e*μ i) (pin i) (msg i)) +
    q*(∑ i,shortCost A U (M-r*μ i)) ≤ 262144*δ := by
  let rankCost (i : ι) := leftRank H a w d n (m-e*μ i) (pin i) (msg i)
  let rightCost (i : ι) := shortCost A U (M-r*μ i)
  have hb : p*(∑ i,rankCost i)+q*(∑ i,rightCost i) ≤ 262144*δ := by
    rw [mul_sum,mul_sum,←sum_add_distrib,←hc,←card_univ,←smul_eq_mul,←sum_const]
    refine sum_le_sum fun i _ => ?_
    obtain ⟨t,ht,hbal⟩ := hm.enough
    have hr := modTest_bound (H:=H) (full_box.mpr ⟨le_rfl,le_rfl⟩)
      hm.degree hm.width (hp i) hbal (show m-e*μ i-μ i ≤ t by omega)
      (physical k a w w d n) phys_le
    have hl := hm.tariff _ (contact_bound hh (hp i).divides)
    rw [Nat.succ_mul,←Nat.sub_sub] at hl
    have hx := (Nat.add_le_add_right (Nat.mul_le_mul_left p hr) (q*rightCost i)).trans hl
    rw [mul_add,add_right_comm] at hx
    exact Nat.le_of_add_le_add_right hx
  exact hb

theorem hybrid_surplus (hh : Atom R H) (hD : 0<D.natDegree)
    (ha : w≤a) (hw : w-Raw.index H≤a-H.totalDegree) (hl : a≤l)
    (hb : H.totalDegree≤a) (hu : Raw.index H≤w)
    (hr : ∑ i,leftRank H a w (131071+D.natDegree) (n+D.natDegree*a) (m-e*μ i)
      (pin i) (msg i) ≤ 262144*δ)
    (hn : altitude (131071+D.natDegree) H+131071*(a-H.totalDegree)≤n)
    (hg : debit l a w H.totalDegree (Raw.index H) n D.natDegree δ c <
      credit l a w H.totalDegree (Raw.index H) n (altitude (131071+D.natDegree) H) D.natDegree) :
    (l+1)*c+(l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (n+D.natDegree*a-altitude (131071+D.natDegree) H) <
      finrank k (archive pin msg (fun i => m-e*μ i) H D (S.swap l) l a w (131071+D.natDegree)
        (n+D.natDegree*a)) := by
  let h := D.natDegree
  let L := altitude (131071+h) H
  let b := H.totalDegree
  let u := Raw.index H
  have h₁ := linear_lower a w (131071+h) (n+h*a)
  have h₂ := residual_columns hn (w-u) h
  have h₃ := full_rank hD ha le_rfl hl
  have h₄ := full_rank hD hw (Nat.sub_le _ _) hl
  have h₅ := (reserve_total (H:=H) (131071+h) (n+h*a)).trans (Nat.add_le_add_right hr _)
  have h₆ := archive_rank (l:=l) hh hD hb hu S.stable pin msg (fun i => m-e*μ i)
    (131071+h) (n+h*a)
  exact Pine71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (sizeBox a w) (sizeBox (a-b) (w-u))
    (degBox a w) (degBox (a-b) (w-u)) (derBox a w) (derBox (a-b) (w-u))
    (poleBox a w) (poleBox (a-b) (w-u)) h₁ h₂ h₃ h₄ h₅ h₆ hg

theorem unit_precision (α β : k) : Precision α β 1 0 := by
  constructor
  · rw [pow_zero]; exact one_dvd _
  rw [map_one,pow_one,lineX,C_dvd_iff_dvd_coeff]
  intro h
  have hh := h 0
  simp only [coeff_one,if_pos rfl] at hh
  have := Polynomial.natDegree_le_of_dvd hh (by simp)
  simp [localX] at this

theorem rise (hh : h≤1069) (H : Form k) :
    altitude 132140 H ≤ altitude (131071+h) H + 1070*H.totalDegree := by
  apply altitude_iff.mpr
  intro x hx
  have hb := Raw.ceiling (131071+h) H x hx
  have ht : x.sum (fun _ v => v) ≤ H.totalDegree := Finset.le_sup (f:=fun y : Shape => y.sum fun _ v => v) hx
  change Finsupp.degree x ≤ H.totalDegree at ht
  nlinarith only [hb,Nat.mul_le_mul_left 1070 ht,Nat.zero_le (h*Finsupp.degree x)]

variable {o : Tiers} {μ₀ : I → ℕ}
theorem hybrid_reject (τ : Swell.Trace ρ fam D S) (hh : Rich fam jets R H n)
    (g : Concrete k fam jets) (hdeg : H.totalDegree≤a)
    (hc : Allows H.totalDegree (Raw.index H) 0 0 n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p (w/3) (2*w/3)=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ₀ i))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H) m e+D.natDegree*a) :
    finrank k (archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b) ≤
    (l+1)*(o.cost a w H.totalDegree (Raw.index H) (w/3) (2*w/3)) + (l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (b-altitude (131071+D.natDegree) H) := by
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b
  have ht' := ht
  simp only [Tiers.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨⟨⟨⟨⟨_,_,_,_,hu,hA,hw,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ht'
  have hn : ¬ toE H ∣ toE (1 : Form k) := by
    rw [map_one]
    exact fun hd => hh.full.prime.irreducible.not_isUnit (isUnit_of_dvd_one hd)
  have ho : Raw.index (1 : Form k)=0 := by simp [Raw.index,weightedTotalDegree]
  have hx : altitude (131071+D.natDegree) (1 : Form k)=0 := by simp [altitude,weightedTotalDegree]
  obtain ⟨U,hU,hi,hj⟩ := τ.step (V:=V) (b:=b) hh g hn
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w)
    (by rw [totalDegree_one,ho];exact hc) ht hμ
    (fun i => unit_precision _ _) (by rw [hx,add_zero];exact ha)
    (by rw [hx,add_zero];exact hb) (by simp only [add_zero]; exact le_rfl)
  have he := hU.trans (show V≤physically k l a w (131071+D.natDegree) b from archive_le)
  have hz := layer_stop (H:=H) (r:=0) he (fun P hP => hj P hP.1)
  rw [layer_start he] at hz
  exact hi.trans (Nat.add_le_add_left hz _)

theorem hybrid_reject9 {o : Nine} (τ : Swell.Trace ρ fam D S) (hh : Rich fam jets R H n)
    (g : Concrete k fam jets) (hdeg : H.totalDegree≤a)
    (hc : Allows H.totalDegree (Raw.index H) 0 0 n p)
    (ht : o.test H.totalDegree (Raw.index H) a w l e p (w/3) (2*w/3)=true)
    (hμ : ∀ i,Precision (grid ρ i) (word ρ fam i) H (μ₀ i))
    (ha : Biv.allowed (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e)
    (hb : b=limitAt (131071+D.natDegree)
      (altitude (131071+D.natDegree) H) m e+D.natDegree*a) :
    finrank k (archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b) ≤
    (l+1)*(o.cost a w H.totalDegree (Raw.index H) (w/3) (2*w/3)) + (l+1)*columns (a-H.totalDegree) (w-Raw.index H) (w-Raw.index H)
      (131071+D.natDegree) (b-altitude (131071+D.natDegree) H) := by
  let V := archive (grid ρ) (word ρ fam) (fun i => m-e*μ₀ i) H D
      (S.swap l) l a w (131071+D.natDegree) b
  have ht' := ht
  simp only [Nine.test,Bool.and_eq_true,decide_eq_true_eq] at ht'
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨_,_,_,_,hu,hA,hw,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := ht'
  have hn : ¬ toE H ∣ toE (1 : Form k) := by
    rw [map_one]
    exact fun hd => hh.full.prime.irreducible.not_isUnit (isUnit_of_dvd_one hd)
  have ho : Raw.index (1 : Form k)=0 := by simp [Raw.index,weightedTotalDegree]
  have hx : altitude (131071+D.natDegree) (1 : Form k)=0 := by simp [altitude,weightedTotalDegree]
  obtain ⟨U,hU,hi,hj⟩ := τ.nineStep (V:=V) (b:=b) hh g hn
    (by omega : H.totalDegree ≤ a) (by omega : Raw.index H ≤ w)
    (by rw [totalDegree_one,ho];exact hc) ht hμ
    (fun i => unit_precision _ _) (by rw [hx,add_zero];exact ha)
    (by rw [hx,add_zero];exact hb) (by simp only [add_zero]; exact le_rfl)
  have he := hU.trans (show V≤physically k l a w (131071+D.natDegree) b from archive_le)
  have hz := layer_stop (H:=H) (r:=0) he (fun P hP => hj P hP.1)
  rw [layer_start he] at hz
  exact hi.trans (Nat.add_le_add_left hz _)

structure Joined (b u n A U L h : ℕ) : Prop where
  witness : ∃ (a w l m e M r p q δ x : ℕ) (payment : ℕ),
    0<r ∧ M≤198 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧
    TwinMeter b u a w m e A U M r p q δ ∧
    Allows b u 0 0 n x ∧ ((∃ o : Tiers, o.test b u a w l e x (w/3) (2*w/3)=true ∧ payment=o.cost a w b u (w/3) (2*w/3)) ∨
      (∃ o : Nine, o.test b u a w l e x (w/3) (2*w/3)=true ∧ payment=o.cost a w b u (w/3) (2*w/3))) ∧
    Biv.allowed (131071+h) L m e ∧ L+131071*(a-b)≤limitAt (131071+h) L m e ∧
    0<p ∧ Cross b u a w l m e payment p
      (262144*δ+q*(132140*degBox A U)+p*262144) (q*r*sizeBox A U)
      (q*(M*178305*sizeBox A U)) L h

structure JointSeed (b u n A U : ℕ) : Prop where
  reduced : A+b≤295 ∧ U+u≤128
  tall : Below b u (295+b) (128+u) n
  care : ∀ L h, h≤1069 → (131071+h)*b≤L → L≤(b+u)*178305 → Joined b u n A U L h

theorem JointSeed.seed (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132140) (τ : Swell.Trace ρ fam D S)
    (s : JointSeed H.totalDegree (Raw.index H) n A U) :
    ∃ F : Form k, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U := by
  by_cases ht : (H.totalDegree+Raw.index H)*178305 ≤ altitude 132140 H
  · exact False.elim (s.tall.sound.not_ge (tall_cost h src ht le_rfl fit).le)
  let d := 131071+D.natDegree
  let L₀ := altitude d H
  have hd : d≤132140 := by have := τ.short; unfold d; omega
  have hl := (altitude_mono hd H).trans (le_of_not_ge ht)
  obtain ⟨a,w,l,m,e,M,r,p,q,δ,x,pm,hr,hM,ha,hw,hlabels,hm,hx,htest,had,hbound,hp,hgood⟩ :=
    (s.care L₀ _ τ.short (altitude_degree _ h.prime.ne_zero) hl).witness
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  let cap := limitAt d L₀ m e+D.natDegree*a
  have hrank := hybrid_rank hm h.toAtom hμ IRSProfile.card_index d cap
  let v := ∑ i,shortCost A U (M-r*μ i)
  have he : v < columns A U U 132140 (M*178305-r*L₀) := by
    by_contra! hle
    have hcol := (linear_lower A U 132140 (M*178305-r*L₀)).trans
      (Nat.add_le_add_right hle _)
    let t := ∑ i,leftRank H a w d cap (m-e*μ i) (grid ρ i) (word ρ fam i)
    have hb : t ≤ 262144*(t/262144+1) := by omega
    have h₀ := hgood.use hp hrank hcol
    obtain ⟨g⟩ := src.table
    rcases htest with ⟨o,htest,rfl⟩|⟨o,htest,rfl⟩
    · have hz := hybrid_reject (b:=cap) τ h g hm.degree hx htest hμ had rfl
      exact hz.not_gt (hybrid_surplus (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
        hb hbound h₀)
    · have hz := hybrid_reject9 (b:=cap) τ h g hm.degree hx htest hμ had rfl
      exact hz.not_gt (hybrid_surplus (S:=S) h.toAtom τ.positive ha hw hlabels hm.degree hm.width
        hb hbound h₀)
  obtain ⟨F,hF,h0,hg⟩ := split_right (pin:=grid ρ) (msg:=word ρ fam) (r₀:=fun i => M-r*μ i) he
  obtain ⟨x,hx⟩ := support_nonempty.mpr h0
  have hp := (Nat.zero_le _).trans_lt (phys_mem.mp hF _ hx).2
  obtain ⟨ha,hh⟩ := (physical_iff hp).mp hF
  obtain ⟨ht,hu⟩ := full_box.mp ha
  have hH := h.prime.ne_zero
  have hx (j : ℕ) : altitude d (H^j*F) = j*altitude d H + altitude d F := by
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ',mul_assoc,altitude_mul hH (mul_ne_zero (pow_ne_zero _ hH) h0),
        ih, Nat.succ_mul]
      omega
  have hf : altitude d (H^r*F) < M*178305 := by
    rw [hx]
    have := (altitude_mono hd F).trans_lt hh
    change altitude d F < M*178305-r*altitude d H at this
    omega
  have hk : altitude 132140 (H*F) < 219*178305 := by
    rw [altitude_mul hH h0]
    have h₁ := rise τ.short H
    have h₂ := Nat.mul_le_mul_right L₀ (show 1≤r from hr)
    have h₃ := s.reduced.1
    unfold L₀ d at *
    omega
  have had : accepts (grid ρ) (word ρ fam) M (H^r*F) := by
    intro i
    rw [map_mul,map_pow]
    refine (pow_dvd_pow _ (show M≤μ i*r+(M-r*μ i) by rw [mul_comm (μ i)]; omega)).trans ?_
    rw [pow_add,pow_mul]
    exact mul_dvd_mul (pow_dvd_pow_of_dvd (hμ i).divides r) (hg i)
  refine regular_tail src.seed h.toAtom h0 ht hu
    (by have := s.reduced.1;omega) (by have := s.reduced.2;omega)
    hk ?_
  intro z hz
  have hv : eval (jets z) (toE (H^r*F)) = 0 := by
    rw [←aeval_eq_eval,←thick_one]
    exact sample_order (j:=0) (g:=178305-d) hz (τ.fits z hz) (by omega)
      (by rw [mul_zero,add_zero];exact hf) had
  rw [map_mul,map_pow,eval_mul,eval_pow] at hv
  rw [map_mul,eval_mul]
  rcases mul_eq_zero.mp hv with h|h
  · rw [eq_zero_of_pow_eq_zero h,zero_mul]
  · rw [h,mul_zero]

structure Bridge where
  top : ℕ
  a : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  e : ℕ
  M : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  bill : ℕ
  price : ℕ
  tiers : Tiers

def Bridge.test (b u n A U i : ℕ) (y : Bridge) :=
  let ⟨j,a,w,l,m,e,M,r,p,q,δ,x,o⟩ := y
  decide (0<r ∧ M≤198 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ U≤A ∧
    (i=131071*b ∨ 132140*b≤ i) ∧ max i (132140*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305 ∧
    Allows b u 0 0 n x ∧ 0<p) &&
    o.test b u a w l e x (w/3) (2*w/3) &&
    (let bound := crossTest b u a w l m e (o.cost a w b u (w/3) (2*w/3)) p
       (262144*δ+q*(132140*degFast A U)+p*262144) (q*r*massFast A U)
       (q*(M*178305*massFast A U))
     bound i 0 && bound (max i (132140*b)) 1069 && bound j 0 && bound j 1069) &&
    twinMeterTest b u a w m e A U M r p q δ

theorem Bridge.sound {y : Bridge} (hy : y.test b u n A U i=true) (hh : h≤1069)
    (hl : i≤L) (hr : L≤y.top) (hd : (131071+h)*b≤L) :
    Joined b u n A U L h := by
  rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,x,o⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp⟩,ho⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hy
  change L≤j at hr
  have had : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hb : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  refine ⟨a,w,l,m,e,M,r,p,q,δ,x,_,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,Or.inl ⟨o,ho,rfl⟩,
    allowed_down had hr hh,hb,hp,?_⟩
  rw [deg_fast hU,mass_fast hU]
  exact Cross.trapezoid had hi hj (crossTest_sound hw hu h₀)
    (crossTest_sound hw hu h₁) (crossTest_sound hw hu h₂) (crossTest_sound hw hu h₃) hh hl hr hd

def bridges (b u n A U j : ℕ) : ℕ → List Bridge → Bool
  | i,[] => decide (j≤ i)
  | i,y::ys => y.test b u n A U i && bridges b u n A U j (y.top+1) ys

theorem bridges.sound {ys : List Bridge} (hy : bridges b u n A U j i ys=true) (hh : h≤1069)
    (hi : i≤L) (hl : L<j) (hd : (131071+h)*b≤L) : Joined b u n A U L h := by
  induction ys generalizing i with
  | nil =>
    rw [bridges,decide_eq_true_eq] at hy
    omega
  | cons y ys ih =>
    rw [bridges,Bool.and_eq_true] at hy
    by_cases hx : L≤y.top
    · exact y.sound hy.1 hh hi hx hd
    exact ih hy.2 (by omega)

structure Arch where
  top : ℕ
  a : ℕ
  w : ℕ
  l : ℕ
  m : ℕ
  e : ℕ
  M : ℕ
  r : ℕ
  p : ℕ
  q : ℕ
  bill : ℕ
  price : ℕ
  tiers : Nine

def Arch.test (b u n A U i : ℕ) (y : Arch) :=
  let ⟨j,a,w,l,m,e,M,r,p,q,δ,x,o⟩ := y
  decide (0<r ∧ M≤198 ∧ w≤a ∧ w-u≤a-b ∧ a≤l ∧ U≤A ∧
    (i=131071*b ∨ 132140*b≤ i) ∧ max i (132140*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305 ∧
    Allows b u 0 0 n x ∧ 0<p) &&
    o.test b u a w l e x (w/3) (2*w/3) &&
    (let bound := crossTest b u a w l m e (o.cost a w b u (w/3) (2*w/3)) p
       (262144*δ+q*(132140*degFast A U)+p*262144) (q*r*massFast A U)
       (q*(M*178305*massFast A U))
     bound i 0 && bound (max i (132140*b)) 1069 && bound j 0 && bound j 1069) &&
    twinMeterTest b u a w m e A U M r p q δ

theorem Arch.sound {y : Arch} (hy : y.test b u n A U i=true) (hh : h≤1069)
    (hl : i≤L) (hr : L≤y.top) (hd : (131071+h)*b≤L) :
    Joined b u n A U L h := by
  rcases y with ⟨j,a,w,l,m,e,M,r,p,q,δ,x,o⟩
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at hy
  obtain ⟨⟨⟨⟨ht,hM,hw,hu,ha,hU,hi,hj,hk,hx,hp⟩,ho⟩,⟨⟨⟨h₀,h₁⟩,h₂⟩,h₃⟩⟩,hm⟩ := hy
  change L≤j at hr
  have had : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hb : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178305-(131071+h)≤j+178305-131071 by omega)
    unfold limitAt
    omega
  refine ⟨a,w,l,m,e,M,r,p,q,δ,x,_,ht,hM,hw,hu,ha,twinMeterTest.sound hm,hx,Or.inr ⟨o,ho,rfl⟩,
    allowed_down had hr hh,hb,hp,?_⟩
  rw [deg_fast hU,mass_fast hU]
  exact Cross.trapezoid had hi hj (crossTest_sound hw hu h₀)
    (crossTest_sound hw hu h₁) (crossTest_sound hw hu h₂) (crossTest_sound hw hu h₃) hh hl hr hd

def arches (b u n A U j : ℕ) : ℕ → List Arch → Bool
  | i,[] => decide (j≤ i)
  | i,y::ys => y.test b u n A U i && arches b u n A U j (y.top+1) ys

theorem arches.sound {ys : List Arch} (hy : arches b u n A U j i ys=true) (hh : h≤1069)
    (hi : i≤L) (hl : L<j) (hd : (131071+h)*b≤L) : Joined b u n A U L h := by
  induction ys generalizing i with
  | nil =>
    rw [arches,decide_eq_true_eq] at hy
    omega
  | cons y ys ih =>
    rw [arches,Bool.and_eq_true] at hy
    by_cases hx : L≤y.top
    · exact y.sound hy.1 hh hi hx hd
    exact ih hy.2 (by omega)

def Band (b u n A U i j : ℕ) :=
  ∀ L h, h≤1069 → i≤L → L<j → (131071+h)*b≤L → Joined b u n A U L h

theorem bandOf (ys : List Bridge) (hy : bridges b u n A U j i ys=true) :
    Band b u n A U i j :=
  fun _ _ hh hi hl hd => bridges.sound hy hh hi hl hd

theorem bandNine (ys : List Arch) (hy : arches b u n A U j i ys=true) :
    Band b u n A U i j :=
  fun _ _ hh hi hl hd => arches.sound hy hh hi hl hd

theorem Band.append (s : Band b u n A U i j) (t : Band b u n A U j l) :
    Band b u n A U i l := by
  intro L h hh hi hl hd
  rcases lt_or_ge L j with hj | hj
  · exact s _ _ hh hi hj hd
  exact t _ _ hh hj hl hd

theorem bridged (hy : Band b u n A U (131071*b) j)
    (ht : (A+b≤295 ∧ U+u≤128) ∧ Tests.Below b u (295+b) (128+u) n ∧ (b+u)*178305<j) :
    JointSeed b u n A U :=
  ⟨ht.1,ht.2.1,fun L h hh hd hl => hy L h hh
    ((Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd) (hl.trans_lt ht.2.2) hd⟩

end Pine71.Contact
end
end UnitSwellTwin

section UnitSoloBound
set_option autoImplicit false
set_option maxHeartbeats 18000000
set_option maxRecDepth 18000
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
variable {p q : ℕ}


variable {ι : Type} [Fintype ι] {pin msg : ι → k} {r₀ : ι → ℕ}
variable {A U M L : ℕ}

open Banner Biv Swell
variable {μ : ι → ℕ} {D : Polynomial k} {S : Axis k} {δ₀ : ℕ}


def appliesSolo (b u x : ℕ) (z : Coupon) :=
  let i := z.w/3
  let j := 2*z.w/3
  z.fst.test b u z.a z.w z.l z.block.scale x i j &&
    decide (z.fst.cost z.a z.w b u i j ≤ z.c)

def Solo (b u n : ℕ) :=
  Below b u (295+b) (128+u) n ∧
  ∀ L h : ℕ,h≤1069 → (131071+h)*b≤L → L<(b+u)*178305 →
   ∃ (a w l m e δ p : ℕ) (o : Tiers), Allows b u 0 0 n p ∧
     o.test b u a w l e p (w/3) (2*w/3)=true ∧ allowed (131071+h) L m e ∧
     Funding b u L h l a w m e δ (o.cost a w b u (w/3) (2*w/3))

theorem solo {x : ℕ} (zs : List Coupon) (hr : ready b u (131071*b) zs=true)
    (hf : zs.all (appliesSolo b u x)=true)
    (hc : Allows b u 0 0 n x ∧ Below b u (295+b) (128+u) n) :
    Solo b u n := by
  refine ⟨hc.2,?_⟩
  intro L h hh hd ht
  have hl := (Nat.mul_le_mul_right _ (Nat.le_add_right ..)).trans hd
  generalize 131071*b=i at hr hl
  induction zs generalizing i with
  | nil => rw [ready,decide_eq_true_eq] at hr;omega
  | cons z zs ih =>
    simp only [ready,Bool.and_eq_true,decide_eq_true_eq] at hr
    rw [List.all_cons,Bool.and_eq_true] at hf
    by_cases he : L≤z.block.top
    · have ⟨ha,hb⟩ := coupon hr.1.1 hr.1.2 hh hl he hd
      obtain ⟨hz,_⟩ := hf
      simp only [appliesSolo,Bool.and_eq_true,decide_eq_true_eq] at hz
      exact ⟨_,_,_,_,_,_,_,_,hc.1,hz.1,ha,cheaper hb hz.2⟩
    exact ih hf.2 z.block.top hr.2 (by omega)

theorem Solo.reject (s : Solo H.totalDegree (Raw.index H) n)
    (src : Source ρ fam R E) (h : Rich fam jets R H n)
    (fit : Fits fam 132140) (τ : Swell.Trace ρ fam D S) : False := by
  by_cases ht : (H.totalDegree+Raw.index H)*178305 ≤ altitude 132140 H
  · exact s.1.sound.not_ge (tall_cost h src ht le_rfl fit).le
  let d := 131071+D.natDegree
  have hd : d≤132140 := by have := τ.short;unfold d;omega
  have hl := (altitude_mono hd H).trans_lt (lt_of_not_ge ht)
  obtain ⟨a,w,l,m,e,δ,p,o,hx,htest,ha,hM⟩ :=
    s.2 _ _ τ.short (altitude_degree _ h.prime.ne_zero) hl
  choose μ hμ using fun i => precision_exists h.toAtom (grid ρ i) (word ρ fam i)
  obtain ⟨g⟩ := src.table
  let cap := limitAt d (altitude d H) m e +D.natDegree*a
  have hz := hybrid_reject (b:=cap) τ h g hM.meter.size hx htest hμ ha rfl
  exact hz.not_gt (archive_surplus h.toAtom τ.positive hM.large hM.small hM.labels
    S.stable hμ IRSProfile.card_index hM.meter hM.whole hM.extra)

end Pine71.Contact
end
end UnitSoloBound

section UnitDebit
set_option autoImplicit false
set_option maxHeartbeats 2100000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
section
noncomputable section
namespace Pine71.Tests
open Layers Raw Census Finset
structure Third where
  plan : Trial
  degree : ℕ
  width : ℕ
  ready : Taxed plan degree width
  done : limits plan (fun e v => decide (graphI e v (plan.price v) true)) = true

def thirdOK (W : Trial) (C : Third) (A U : ℕ) (b u n floor e v : ℕ) :=
  let V := C.plan
  let burden := n+295+V.price (U-v)
  let m := target-burden-1
  decide (graphI e v (W.price v) true ∨
    (V.r≤b+e ∧ V.t≤u+v ∧ Ahead b u floor V.z ∧ Ahead e v (W.price v) V.z ∧
     0<C.degree ∧ 0<C.width ∧ A≤C.degree+e ∧ U≤C.width+v ∧ burden < target ∧
     (graphI e v m true ∨ (v≤4 ∧ e≤38 ∧ due v ≤ m) ∨
       (priority b u < priority e v ∧ primary.price v ≤ m) ∨
       (e=b ∧ v=u ∧ n≤m) ∨
       (v=6 ∧ 2≤e ∧ e≤5 ∧ income e v≤m))))

def paidOK (W : Trial) (A U : ℕ) (next : ℕ → ℕ → Third)
    (b u n floor : ℕ) (xs : List (Voucher b u floor)) :=
  decide (W.r ≤ b ∧ W.t ≤ u ∧ Ahead b u floor W.z ∧
      n+295+W.price U < target) &&
    limits W (fun e v =>
      decide (v≤12 ∧ e≤broad.limit v ∧ (Below e v (295+e) (128+v) (W.price v))) &&
        (listed xs e v (W.price v) || thirdOK W (next e v) A U b u n floor e v))

def Compact (b u floor A U : ℕ) :=
  (0<A ∧ 0<U ∧ Contact.TwinPlan b u floor A U)

structure CompactBill (b u n floor : ℕ) : Prop where
  ready : ∃ (W : Trial) (A U : ℕ) (xs : List (Voucher b u floor)) (next : ℕ → ℕ → Third),
    (0<A ∧ 0<U ∧ (Contact.TwinPlan b u floor A U ∨ Contact.JointSeed b u floor A U)) ∧ Trimmed W A U ∧ 
      paidOK W A U next b u n floor xs=true

end Pine71.Tests
end
end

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
variable {p q : ℕ}


variable {W : Trial} {A U floor : ℕ}

theorem recoverSecond (src : Source ρ fam R E) (fit : Fits fam 132140)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : 0<A ∧ 0<U ∧ ∃ F, Seed fam jets (H*F) ∧ F.totalDegree ≤ A ∧ Raw.index F ≤ U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+295+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (295+e) (128+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  obtain ⟨q⟩ := src.table
  obtain ⟨hA,hU,plan⟩ := hs
  obtain ⟨F,hF,hbF,huF⟩ := plan
  have hnF := right_ne_zero_of_mul hF.ne
  have hx : (H*F).totalDegree ≤ A+H.totalDegree := by
    rw [totalDegree_mul_of_isDomain h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right hbF _
  have hy : Raw.index (H*F) ≤ U+Raw.index H := by
    rw [index_mul h.prime.ne_zero hnF,add_comm]
    exact Nat.add_le_add_right huF _
  have h' : Rich fam jets (H*F) H floor :=
    ⟨⟨h.prime,dvd_mul_right ..,h.positive⟩,h.full,h.large⟩
  obtain ⟨G,hG⟩ := hF.retry_cap q.toSetup h'.divides hy
    (lt_of_le_of_lt (Nat.add_le_add_right (Nat.add_le_add_right hn 295) _) h₄)
  obtain ⟨hg,hk⟩ := hG.focus_trim q hF hw
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt hA)];exact hx)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt hU)];exact hy)
    (h'.reserve q.toSetup h₁ h₂ h₃.sound)
  have hl := (hb _ _ (hg.possible hF hk))
  have ret := hG.return_to src.seed h.divides q.toSetup hg hl
  exact ⟨G,ret,⟨ret.toAtom,hg.full,hg.large⟩,hk,H*F,hF,hG,hx,hy,h'.divides⟩

theorem compactSecond (src : Source ρ fam R E) (fit : Fits fam 132140)
    (h : Rich fam jets R H floor) (hn : (hits fam jets H).card ≤ n)
    (hs : Compact H.totalDegree (Raw.index H) floor A U) (hw : Trimmed W A U)
    (h₁ : W.r≤H.totalDegree) (h₂ : W.t≤Raw.index H)
    (h₃ : Ahead H.totalDegree (Raw.index H) floor W.z)
    (h₄ : n+295+W.price U<target)
    (hb : ∀ e v, possible W e v → Below e v (295+e) (128+v) (W.price v)) :
    ∃ G, Excess fam jets R H G W ∧ Rich fam jets R G (W.price (Raw.index G)) ∧
      G.totalDegree ≤ W.limit (Raw.index G) ∧
      ∃ S, Seed fam jets S ∧ Excess fam jets S H G W ∧
        S.totalDegree ≤ A+H.totalDegree ∧ Raw.index S ≤ U+Raw.index H ∧ H ∣ S := by
  exact recoverSecond src fit h hn ⟨hs.1,hs.2.1,hs.2.2.seed src h fit⟩ hw h₁ h₂ h₃ h₄ hb

variable {D : Polynomial k} {S : Banner.Axis k}

theorem advanceCompact {floor : ℕ} (src : Source ρ fam R E) (fit : Fits fam 132140)
    (τ : Swell.Trace ρ fam D S)
    (h : Rich fam jets R H floor) (pick : ShortPick fam jets R H)
    (early : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G ≤ 4 →
      G.totalDegree ≤ 38 → (hits fam jets G).card ≤ due (Raw.index G))
    (six : ∀ {G : Form k} {n : ℕ}, Rich fam jets R G n → Raw.index G=6 →
      2 ≤ G.totalDegree → G.totalDegree ≤ 5 →
      (hits fam jets G).card ≤ income G.totalDegree (Raw.index G))
    (bill : CompactBill H.totalDegree (Raw.index H) n floor) :
    Rich fam jets R H n := by
  obtain ⟨q⟩ := src.table
  obtain ⟨W,A,U,xs,next,hs,hw,ok⟩ := bill.ready
  rw [paidOK,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨h₁,h₂,h₃,h₄⟩,h₅⟩ := ok
  refine ⟨h.toAtom,h.full,lt_of_not_ge fun hn => ?_⟩
  obtain ⟨G,hG,h',hk,R₀,hr,hg,ha,hk',hd⟩ := recoverSecond src fit h hn
    ⟨hs.1,hs.2.1,hs.2.2.elim (fun t => t.seed src h fit) (fun t => t.seed src h fit τ)⟩ hw h₁ h₂ h₃ h₄
    (by
      intro e v ht
      have h₆ := limits_sound h₅ ht
      rw [Bool.and_eq_true,decide_eq_true_eq] at h₆
      exact h₆.1.2.2)
  have ht := limits_sound h₅ (h'.possible src.seed hk)
  rw [Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at ht
  obtain ⟨⟨hu,hb,_⟩,hx|ht⟩ := ht
  · exact Swell.voucher_reject τ src h h' hG.coprime hx
  unfold thirdOK at ht
  rcases of_decide_eq_true ht with he|⟨hd₁,hd₂,hf₁,hf₂,pa,pv,ca,cv,fee,choice⟩
  · exact h'.reject q src.seed (graph_sound he)
  let C := next G.totalDegree (Raw.index G)
  let V := C.plan
  have hm : (hits fam jets G).card ≤ target-(n+295+V.price (U-Raw.index G))-1 := by
    rcases choice with he|⟨hl,hu',he⟩|⟨ha,hb'⟩|⟨ha,hb',hc⟩|⟨hu',hl,hh,hc⟩
    · exact h'.graph q src.seed (graph_sound he) (fun _ => rfl)
    · exact (early h' hl (by omega)).trans he
    · exact (pick.1 G h'.toAtom ⟨hu,hb⟩ ha).trans hb'
    · exact (pick.2 G h'.toAtom ha hb').trans (hn.trans hc)
    · exact (six h' hu' hl hh).trans hc
  have hrH : Rich fam jets R₀ H floor :=
    ⟨⟨h.prime,hd,h.positive⟩,h.full,h.large⟩
  have hrG : Rich fam jets R₀ G (W.price (Raw.index G)) :=
    ⟨hg.toAtom,h'.full,h'.large⟩
  have hp : Reserve fam jets R₀ (H*G) V :=
    hg.reserve q.toSetup hrH hrG hd₁ hd₂ hf₁.sound hf₂.sound
  have hu' : Raw.index R₀ ≤ U-Raw.index G + Raw.index (H*G) := by
    rw [index_mul h.prime.ne_zero h'.prime.ne_zero];omega
  have hc : (hits fam jets (H*G)).card+295+V.price (U-Raw.index G)<target := by
    rw [hits,locus_mul]
    have hb := (card_union_le (hits fam jets H) (hits fam jets G)).trans (Nat.add_le_add hn hm)
    unfold hits at hb
    change n+295+V.price (U-Raw.index G)<target at fee
    omega
  obtain ⟨Q,hQ⟩ := hr.retry_cap (W:=V) q.toSetup hg.joint hu' hc
  change 0<C.degree at pa
  change 0<C.width at pv
  change A ≤ C.degree + G.totalDegree at ca
  change U ≤ C.width + Raw.index G at cv
  obtain ⟨hq,hq'⟩ := hQ.focus_tax q hr C.ready pa pv
    (by rw [limitA,ite_eq_right (Nat.ne_of_gt pa),
         totalDegree_mul_of_isDomain h.prime.ne_zero h'.prime.ne_zero];omega)
    (by rw [limitU,ite_eq_right (Nat.ne_of_gt pv), index_mul h.prime.ne_zero h'.prime.ne_zero];omega) hp
  exact hq.reject q hr
    (graph_sound (of_decide_eq_true (limits_sound C.done (hq.possible hr hq'))))

end Pine71.Contact
end
end UnitDebit
end PartP16Slateord9_5
