import ProximityPrize.SubmissionLower.P16Arc037
import ProximityPrize.SubmissionLower.P16CliffWindow
import ProximityPrize.SubmissionLower.P16BevelRank
import ProximityPrize.SubmissionLower.P16BevelQuartic
import ProximityPrize.SubmissionLower.P16Arc029
import ProximityPrize.SubmissionLower.P16LinearGraph
import ProximityPrize.SubmissionLower.P16Slateord6_19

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
  decide (d≤e ∧ (i=131071*b ∨ 132101*b≤ i) ∧ max i (132101*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132101*b)) 1030 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1030 &&
    rillMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.rillSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.rillCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1030) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178315-(131071+h)≤j+178315-131071 by omega)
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
      (δ+(1030-h₀)*Z₀+L*σ) L h₀ := by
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
  edge (x.bound 0+x.lower*σ) c x.lower 0 && edge (x.charge+max x.lower (132101*b)*σ) c (max x.lower (132101*b)) 1030 &&
  edge (x.bound 0+x.upper*σ) c x.upper 0 && edge (x.charge+x.upper*σ) c x.upper 1030 &&
  wingCheck b u a w z p L₀ t r L₁ x.level x.stride (x.charge+x.upper*σ) x.order x.wage x.rebate

theorem Window.wing_sound {x : Window}
    (hx : x.wing T b u g a w z p t r l d c σ=true)
    (hh : h≤1030) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left x.stride (show L+178315-(131071+h)≤x.upper+178315-131071 by omega)
    unfold limitAt
    omega
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132101*b≤x.lower := by omega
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
  ∀ h L g,h≤1030 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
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
  decide (d≤e ∧ (i=131071*b ∨ 132101*b≤ i) ∧ max i (132101*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132101*b)) 1030 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1030 &&
    flexMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.brookSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.brookCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1030) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178315-(131071+h)≤j+178315-131071 by omega)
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
  decide (d≤e ∧ (i=131071*b ∨ 132101*b≤ i) ∧ max i (132101*b)≤j ∧
    e*(j+178315-131071)+j+131071*(a-b)≤m*178315) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132101*b)) 1030 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1030 &&
    shoreMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.shoreSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.shoreCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1030) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178315-(131071+h)≤j+178315-131071 by omega)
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

section UnitVale6x2
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x2k0 : List Node := [⟨1165,8790838⟩,⟨1729,9255794⟩,⟨2483,9961130⟩,⟨4458,11926151⟩,⟨7093,14611580⟩,⟨7688,14693773⟩,⟨8482,15004516⟩,⟨9275,15455295⟩,⟨10334,16190846⟩,⟨10971,16682191⟩,⟨11822,17378273⟩,⟨12672,18107214⟩,⟨13806,19117615⟩,⟨15790,20955774⟩,⟨16924,22033847⟩,⟨18437,23493617⟩,⟨20669,25678995⟩,⟨23646,28633166⟩,⟨26622,31615331⟩,⟨30592,35622093⟩,⟨33568,38639960⟩,⟨37538,42678761⟩,⟨41507,46727080⟩,⟨46800,52137229⟩]
theorem card_Vale6x2k0 : Card 2 6 104000 46800 177840 116 1906208513387786221305 := by
  have hp : pageMix 2 6 104000 46800 177840 116 639 8545471 ns_Vale6x2k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x2k0_0 : Coverage 2 6 104000 46800 46800 46800 6 6 177840 116 1906208513387786221305 1394240 1426593 0 6 :=
  agree (xs:=[⟨77411,116,1426592,2796397046546642278,0⟩]) (by decide +kernel)

theorem edge_Vale6x2k0 : Coverage 2 6 104000 46800 46800 46800 6 6 177840 116 1906208513387786221305 1394240 1426593 0 6 :=
  pass_Vale6x2k0_0
end Pine71.Bevel
end UnitVale6x2

section UnitVale6x3
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x3k0 : List Node := [⟨946,6957474⟩,⟨1386,7312966⟩,⟨1974,7857314⟩,⟨3515,9384055⟩,⟨5571,11476260⟩,⟨6217,11595521⟩,⟨6586,11747480⟩,⟨7080,12012354⟩,⟨7942,12586664⟩,⟨9092,13486590⟩,⟨9784,14073298⟩,⟨10708,14891137⟩,⟨11632,15737027⟩,⟨12864,16895157⟩,⟨15020,18975748⟩,⟨17895,21812560⟩,⟨20319,24236155⟩,⟨23553,27496259⟩,⟨26787,30775518⟩,⟨31099,35166296⟩,⟨34332,38467449⟩,⟨38644,42878456⟩,⟨42955,47294965⟩,⟨48705,53192664⟩]
theorem card_Vale6x3k0 : Card 3 6 104000 48705 258136 104 2057568311104241094783 := by
  have hp : pageMix 3 6 104000 48705 258136 104 536 6773725 ns_Vale6x3k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x3k0_0 : Coverage 3 6 104000 48705 48705 48705 6 6 258136 104 2057568311104241094783 1576360 1604917 0 6 :=
  agree (xs:=[⟨77416,104,1604916,3193152865244093445,0⟩]) (by decide +kernel)

theorem edge_Vale6x3k0 : Coverage 3 6 104000 48705 48705 48705 6 6 258136 104 2057568311104241094783 1576360 1604917 0 6 :=
  pass_Vale6x3k0_0
end Pine71.Bevel
end UnitVale6x3

section UnitVale6x4
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x4k0 : List Node := [⟨1540,7424319⟩,⟨2385,7826720⟩,⟨3229,8310329⟩,⟨4356,9027151⟩,⟨4395,9053700⟩,⟨4764,9075044⟩,⟨5310,9200108⟩,⟨5855,9407236⟩,⟨6582,9776043⟩,⟨7127,10104088⟩,⟨7854,10592824⟩,⟨8581,11126271⟩,⟨9552,11890609⟩,⟨10824,12956726⟩,⟨12522,14458053⟩,⟨14219,16018183⟩,⟨16482,18159343⟩,⟨18868,20466522⟩,⟨22050,23594347⟩,⟨25232,26760088⟩,⟨29475,31019073⟩,⟨33717,35305141⟩,⟨39375,41049881⟩,⟨44678,46453300⟩,⟨46800,48627773⟩]
theorem card_Vale6x4k0 : Card 4 6 104000 46800 748800 2017 1759492078243937399297 := by
  have hp : pageMix 4 6 104000 46800 748800 2017 907 7269591 ns_Vale6x4k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x4k0_0 : Coverage 4 6 104000 46800 46800 46800 6 6 748800 2017 1759492078243937399297 1678480 1783241 0 6 :=
  agree (xs:=[⟨96005,2017,1680116,3059165576435277776,0⟩,⟨96010,2017,1681752,3059553305212933172,0⟩,⟨96047,2017,1685026,3062423120969650836,0⟩,⟨96084,2017,1688300,3065294033019167412,0⟩,⟨96121,2017,1691574,3068166039919072820,0⟩,⟨96158,2017,1694847,3071039140224385191,0⟩,⟨96195,2017,1698121,3073913332487540493,0⟩,⟨96232,2017,1701395,3076788615258402923,0⟩,⟨96269,2017,1704669,3079664987084254497,0⟩,⟨96306,2017,1707942,3082542446509805479,0⟩,⟨96343,2017,1711216,3085420992077183933,0⟩,⟨96418,2017,1717764,3091259207933772061,0⟩,⟨96492,2017,1724311,3097023937050789663,0⟩,⟨96566,2017,1730859,3102825608040966664,0⟩,⟨96650,2018,1737406,3108677277994137198,0⟩,⟨96714,2017,1743954,3114533420359376293,0⟩,⟨96788,2017,1750501,3120394023403017805,0⟩,⟨96862,2017,1757049,3126259075346415726,0⟩,⟨96936,2017,1763596,3132128564365944184,0⟩,⟨97010,2017,1770144,3138002478592997443,0⟩,⟨97084,2017,1776692,3143880806113989903,0⟩,⟨97159,2017,1783240,3149843061391760511,0⟩]) (by decide +kernel)

theorem edge_Vale6x4k0 : Coverage 4 6 104000 46800 46800 46800 6 6 748800 2017 1759492078243937399297 1678480 1783241 0 6 :=
  pass_Vale6x4k0_0
end Pine71.Bevel
end UnitVale6x4

section UnitVale6x5
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x5k0 : List Node := [⟨1632,7867000⟩,⟨2527,8293145⟩,⟨3422,8805915⟩,⟨4616,9565294⟩,⟨4657,9593420⟩,⟨5059,9617261⟩,⟨5651,9755991⟩,⟨6242,9984647⟩,⟨7032,10391373⟩,⟨7623,10751586⟩,⟨8413,11288416⟩,⟨9202,11872707⟩,⟨10255,12708017⟩,⟨11635,13871923⟩,⟨13477,15508596⟩,⟨15318,17207633⟩,⟨17774,19538382⟩,⟨20363,22047671⟩,⟨23815,25446921⟩,⟨27267,28885931⟩,⟨31871,33512041⟩,⟨37625,39333700⟩,⟨40913,42673649⟩,⟨45298,47138499⟩,⟨50669,52657136⟩]
theorem card_Vale6x5k0 : Card 5 6 104000 50669 723191 2050 2288596313298699703886 := by
  have hp : pageMix 5 6 104000 50669 723191 2050 961 7703024 ns_Vale6x5k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x5k0_0 : Coverage 5 6 104000 50669 50669 50669 6 6 723191 2050 2288596313298699703886 1780600 1961565 0 6 :=
  agree (xs:=[⟨97499,2050,1783426,3692027582985984547,0⟩,⟨97531,2050,1786254,3694978082738862271,0⟩,⟨97596,2050,1791909,3700974113973768766,0⟩,⟨97661,2050,1797564,3706973928684964983,0⟩,⟨97726,2050,1803219,3712977517887238818,0⟩,⟨97791,2050,1808874,3718984872570827601,0⟩,⟨97856,2050,1814529,3724995983701430026,0⟩,⟨97987,2050,1825840,3737122061991848376,0⟩,⟨98117,2050,1837150,3749170548558220728,0⟩,⟨98247,2050,1848460,3761233878165058336,0⟩,⟨98377,2050,1859770,3773311977258586263,0⟩,⟨98528,2052,1871081,3785500217286458832,0⟩,⟨98832,2056,1893701,3810128074779093072,0⟩,⟨99137,2060,1916322,3834911233638590088,0⟩,⟨99287,2050,1938943,3859659175954056653,0⟩,⟨99548,2050,1961564,3884561651816458376,0⟩]) (by decide +kernel)

theorem edge_Vale6x5k0 : Coverage 5 6 104000 50669 50669 50669 6 6 723191 2050 2288596313298699703886 1780600 1961565 0 6 :=
  pass_Vale6x5k0_0
end Pine71.Bevel
end UnitVale6x5

section UnitVale6x6
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x6k0 : List Node := [⟨1620,7815170⟩,⟨2510,8238707⟩,⟨3399,8747916⟩,⟨4586,9502725⟩,⟨4626,9529560⟩,⟨4989,9549240⟩,⟨5528,9665535⟩,⟨6066,9860276⟩,⟨6785,10210656⟩,⟨8042,10993056⟩,⟨8760,11506881⟩,⟨9718,12245143⟩,⟨10974,13279659⟩,⟨12650,14741240⟩,⟨14326,16265427⟩,⟨16561,18362212⟩,⟨18917,20625440⟩,⟨22060,23699380⟩,⟨25202,26813279⟩,⟨29392,31006680⟩,⟨34629,36289680⟩,⟨37621,39321884⟩,⟨41612,43377630⟩,⟨43008,44798692⟩,⟨46500,48389559⟩]
theorem card_Vale6x6k0 : Card 6 6 104000 46500 774409 1917 1888853309780240016406 := by
  have hp : pageMix 6 6 104000 46500 774409 1917 954 7652831 ns_Vale6x6k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x6k0_0 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1888853309780240016406 1782720 1950142 0 6 :=
  agree (xs:=[⟨96155,1917,1785509,3110926488569917806,0⟩,⟨96185,1917,1788299,3113293725101545921,0⟩,⟨96215,1917,1791089,3115661720490604436,0⟩,⟨96245,1917,1793880,3118052662746230942,0⟩,⟨96315,1918,1799461,3122773694786850232,0⟩,⟨96386,1919,1805042,3127592129524663415,0⟩,⟨96456,1920,1810622,3132338003343574755,0⟩,⟨96516,1920,1816203,3137115239141582332,0⟩,⟨96587,1921,1821784,3141928641248775952,0⟩,⟨96658,1922,1827365,3146752236570500219,0⟩,⟨96789,1923,1838526,3156387392408120962,0⟩,⟨96930,1925,1849688,3165961454754542788,0⟩,⟨97062,1926,1860849,3175708798010075992,0⟩,⟨97204,1928,1872011,3185387862189244657,0⟩,⟨97335,1929,1883172,3195079108984919422,0⟩,⟨97478,1931,1894334,3204863406732501927,0⟩,⟨97610,1932,1905495,3214660000676983692,0⟩,⟨97753,1934,1916657,3224468845035694698,0⟩,⟨97686,1917,1927818,3234208678151126853,0⟩,⟨97806,1917,1938980,3243960469482042108,0⟩,⟨97926,1917,1950141,3253724173512596463,0⟩]) (by decide +kernel)

private theorem pass_Vale6x6k0_1 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1888853309780240016406 1950142 2139889 0 6 :=
  agree (xs:=[⟨98046,1917,1961303,3263499744441825918,0⟩,⟨98166,1917,1972464,3273287136183646473,0⟩,⟨98286,1917,1983626,3283086302366854128,0⟩,⟨98406,1917,1994787,3292897196335124883,0⟩,⟨98526,1917,2005949,3302719771147014738,0⟩,⟨98646,1917,2017110,3312553979575959693,0⟩,⟨98766,1917,2028272,3322399774110275748,0⟩,⟨98886,1917,2039433,3332257106953158903,0⟩,⟨99006,1917,2050595,3342125930022685158,0⟩,⟨99126,1917,2061756,3352006194951810513,0⟩,⟨99246,1917,2072918,3361897853088370968,0⟩,⟨99366,1917,2084079,3371800855495082523,0⟩,⟨99486,1917,2095241,3381715152949541178,0⟩,⟨99606,1917,2106402,3391640695944222933,0⟩,⟨99727,1917,2117564,3401660287739708386,0⟩,⟨99847,1917,2128726,3411608264821168041,0⟩,⟨99967,1917,2139888,3421567336788670196,0⟩]) (by decide +kernel)

theorem edge_Vale6x6k0 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1888853309780240016406 1782720 2139889 0 6 :=
  (Coverage.join pass_Vale6x6k0_0 pass_Vale6x6k0_1)
end Pine71.Bevel
end UnitVale6x6

section UnitVale6x7
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x7k0 : List Node := [⟨1516,7309142⟩,⟨2348,7705221⟩,⟨3179,8181258⟩,⟨4289,8887136⟩,⟨4327,8913620⟩,⟨4954,8982404⟩,⟨5842,9295791⟩,⟨6730,9769804⟩,⟨7914,10557710⟩,⟨8627,11090154⟩,⟨9579,11848601⟩,⟨10530,12646885⟩,⟨11799,13758163⟩,⟨12750,14616804⟩,⟨14019,15788369⟩,⟨15287,16981691⟩,⟨16979,18600476⟩,⟨19475,21028069⟩,⟨22805,24315911⟩,⟨26135,27640116⟩,⟨30575,32108329⟩,⟨35015,36603243⟩,⟨40935,42622937⟩,⟨43155,44885844⟩,⟨48705,50601362⟩]
theorem card_Vale6x7k0 : Card 7 6 104000 48705 884504 1902 2200293588586576759856 := by
  have hp : pageMix 7 6 104000 48705 884504 1902 893 7156911 ns_Vale6x7k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x7k0_0 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2200293588586576759856 1834840 2046315 0 6 :=
  agree (xs:=[⟨97413,1982,1838615,3466034823123362859,0⟩,⟨97455,1982,1842391,3469700819533013637,0⟩,⟨97507,1983,1846167,3473324407656310233,0⟩,⟨97549,1983,1849944,3477005652185265702,0⟩,⟨97602,1984,1853720,3480707268487203830,0⟩,⟨97644,1984,1857496,3484404982876768662,0⟩,⟨97739,1985,1865049,3491810825311977138,0⟩,⟨97845,1987,1872601,3499236448582919540,0⟩,⟨97940,1988,1880154,3506642094187553285,0⟩,⟨98035,1989,1887707,3514067270406694062,0⟩,⟨98130,1990,1895260,3521499006832413402,0⟩,⟨98225,1991,1902812,3528937178198513058,0⟩,⟨98321,1992,1910365,3536470433640662250,0⟩,⟨98416,1993,1917918,3543921504324433237,0⟩,⟨97494,1902,1925471,3550934888071349918,0⟩,⟨97677,1904,1940576,3565245422756863437,0⟩,⟨97861,1906,1955682,3579681808624355254,0⟩,⟨98057,1909,1970787,3594204024246947480,0⟩,⟨98241,1911,1985892,3608673945005652962,0⟩,⟨98611,1915,2016103,3637907117015354074,0⟩,⟨98995,1920,2046314,3667433445009202051,0⟩]) (by decide +kernel)

private theorem pass_Vale6x7k0_1 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2200293588586576759856 2046315 2318213 0 6 :=
  agree (xs:=[⟨99380,1925,2076525,3697150684801351789,0⟩,⟨99754,1929,2106735,3727041819217316974,0⟩,⟨99751,1902,2136946,3756570805734021460,0⟩,⟨100073,1902,2167157,3786281273771115459,0⟩,⟨100395,1902,2197368,3816080372600931809,0⟩,⟨100718,1902,2227579,3846060038413108281,0⟩,⟨101040,1902,2257790,3876033606031807397,0⟩,⟨101363,1902,2288001,3906186194931876482,0⟩,⟨101685,1902,2318212,3936330039520181266,0⟩]) (by decide +kernel)

theorem edge_Vale6x7k0 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2200293588586576759856 1834840 2318213 0 6 :=
  (Coverage.join pass_Vale6x7k0_0 pass_Vale6x7k0_1)
end Pine71.Bevel
end UnitVale6x7

section UnitVale6x8
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x8k0 : List Node := [⟨1639,7903830⟩,⟨2538,8331619⟩,⟨3437,8846463⟩,⟨4637,9609422⟩,⟨4679,9638740⟩,⟨5092,9663251⟩,⟨5699,9808234⟩,⟨6306,10046730⟩,⟨7116,10469075⟩,⟨8533,11398507⟩,⟨9343,12003046⟩,⟨10423,12865425⟩,⟨11839,14066106⟩,⟨13729,15752520⟩,⟨15619,17502563⟩,⟨18139,19900244⟩,⟨20796,22480594⟩,⟨24339,25974800⟩,⟨27882,29508604⟩,⟨32606,34259527⟩,⟨35305,36987743⟩,⟨38904,40636904⟩,⟨42953,44753944⟩,⟨43628,45441253⟩,⟨51896,53954333⟩]
theorem card_Vale6x8k0 : Card 8 6 104000 51896 850415 1931 2766772846233070485459 := by
  have hp : pageMix 8 6 104000 51896 850415 1931 965 7739422 ns_Vale6x8k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x8k0_0 : Coverage 8 6 104000 51896 51896 51896 6 6 850415 1931 2766772846233070485459 1946960 2496537 0 6 :=
  agree (xs:=[⟨98609,1977,1951252,4068938272583454870,0⟩,⟨98656,1977,1955546,4073670141975998147,0⟩,⟨98774,1979,1964133,4083342101655579119,0⟩,⟨98881,1980,1972720,4093023551713944061,0⟩,⟨98999,1982,1981307,4102713585594129287,0⟩,⟨99224,1985,1998481,4122121656287804447,0⟩,⟨99450,1988,2015656,4141667481287294460,0⟩,⟨99665,1990,2032830,4161304061983235917,0⟩,⟨99892,1993,2050004,4181026711282536499,0⟩,⟨100348,1999,2084353,4220787669191484755,0⟩,⟨100806,2005,2118701,4260901193820588143,0⟩,⟨100280,1931,2153050,4298651587525850083,0⟩,⟨100652,1931,2187398,4337575301833665115,0⟩,⟨101024,1931,2221747,4376629679561886865,0⟩,⟨101847,1937,2290444,4455918391654816986,0⟩,⟨102512,1931,2359141,4536123377159303895,0⟩,⟨103257,1931,2427838,4617046650333771417,0⟩,⟨104001,1931,2496536,4698348875731200664,0⟩]) (by decide +kernel)

theorem edge_Vale6x8k0 : Coverage 8 6 104000 51896 51896 51896 6 6 850415 1931 2766772846233070485459 1946960 2496537 0 6 :=
  pass_Vale6x8k0_0
end Pine71.Bevel
end UnitVale6x8

section UnitVale6x9
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x9k0 : List Node := [⟨1662,8014768⟩,⟨2574,8448642⟩,⟨3486,8970844⟩,⟨4702,9743849⟩,⟨4744,9772640⟩,⟨5100,9789930⟩,⟨5631,9900188⟩,⟨6162,10086534⟩,⟨6871,10423321⟩,⟨8111,11179880⟩,⟨8819,11678451⟩,⟨9765,12397581⟩,⟨11004,13406738⟩,⟨12658,14836397⟩,⟨14311,16329177⟩,⟨16516,18386472⟩,⟨18840,20609433⟩,⟨21940,23631356⟩,⟨25039,26694888⟩,⟨29173,30824249⟩,⟨31387,33049756⟩,⟨34339,36028153⟩,⟨37291,39016422⟩,⟨41228,43013476⟩,⟨46051,47969835⟩]
theorem card_Vale6x9k0 : Card 9 6 104000 46051 842754 1856 2053488631934632390073 := by
  have hp : pageMix 9 6 104000 46051 842754 1856 979 7848115 ns_Vale6x9k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x9k0_0 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2053488631934632390073 1979080 2166111 0 6 :=
  agree (xs:=[⟨97588,1856,1981540,3219223710863283246,0⟩,⟨97593,1856,1984000,3219626939208674529,0⟩,⟨97644,1856,1988922,3223741118169457946,0⟩,⟨97695,1856,1993844,3227857571833403946,0⟩,⟨97747,1856,1998766,3232057079664846506,0⟩,⟨97798,1856,2003688,3236178119522230481,0⟩,⟨97849,1856,2008610,3240301426330054369,0⟩,⟨97947,1856,2013532,3248230997180774706,0⟩,⟨97952,1856,2018454,3248635790958852508,0⟩,⟨98054,1856,2028297,3256898320328487761,0⟩,⟨98157,1856,2038141,3265251003534147141,0⟩,⟨98259,1856,2047985,3273531631433227434,0⟩,⟨98362,1856,2057829,3281902547771841843,0⟩,⟨98464,1856,2067672,3290201189146642076,0⟩,⟨98567,1856,2077516,3298590252286947426,0⟩,⟨98669,1856,2087360,3306906821204999749,0⟩,⟨98772,1856,2097204,3315313943928374078,0⟩,⟨98874,1856,2107047,3323648353578467891,0⟩,⟨98977,1856,2116891,3332073447778931361,0⟩,⟨99079,1856,2126735,3340425610471113314,0⟩,⟨99182,1856,2136579,3348868587155328213,0⟩,⟨99284,1856,2146422,3357256407433584151,0⟩,⟨99387,1856,2156266,3365817285571878469,0⟩,⟨99489,1856,2166110,3374303974685704079,0⟩]) (by decide +kernel)

private theorem pass_Vale6x9k0_1 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2053488631934632390073 2166111 2291619 0 6 :=
  agree (xs:=[⟨99592,1856,2175954,3382882857012746968,0⟩,⟨99694,1856,2185797,3391387329061885323,0⟩,⟨99797,1856,2195641,3399984121505836037,0⟩,⟨99899,1856,2205485,3408506282837474821,0⟩,⟨100002,1856,2215329,3417120890328219860,0⟩,⟨100104,1856,2225172,3425660646300961176,0⟩,⟨100207,1856,2235016,3434292972770104524,0⟩,⟨100258,1856,2239938,3438570514902941940,0⟩,⟨100309,1856,2244860,3442850227753964869,0⟩,⟨100361,1856,2249782,3447216088420805828,0⟩,⟨100412,1856,2254704,3451500176134837858,0⟩,⟨100463,1856,2259625,3455786425503895276,0⟩,⟨100514,1856,2264547,3460074833511248148,0⟩,⟨100566,1856,2269469,3464449547358469268,0⟩,⟨100612,1856,2271930,3468321351988179133,0⟩,⟨100617,1856,2274391,3468742305738899492,0⟩,⟨100643,1856,2276852,3470931598219735126,0⟩,⟨100668,1856,2279313,3473037213602087298,0⟩,⟨100694,1856,2281774,3475227600725370948,0⟩,⟨100720,1856,2284235,3477418545302901769,0⟩,⟨100745,1856,2286696,3479525748109969364,0⟩,⟨100766,1856,2287927,3481296196214176893,0⟩,⟨100771,1856,2289157,3481717784978494470,0⟩,⟨100791,1856,2290388,3483404345721824635,0⟩,⟨100796,1856,2291618,3483826037314716946,0⟩]) (by decide +kernel)

private theorem pass_Vale6x9k0_2 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2053488631934632390073 2291619 2294080 0 6 :=
  agree (xs:=[⟨100809,1856,2292848,3484922531655955244,0⟩,⟨100822,1856,2294079,3486019164911910900,0⟩]) (by decide +kernel)

theorem edge_Vale6x9k0 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2053488631934632390073 1979080 2294080 0 6 :=
  (Coverage.join pass_Vale6x9k0_0 (Coverage.join pass_Vale6x9k0_1 pass_Vale6x9k0_2))
private def ns_Vale6x9k1 : List Node := [⟨1730,8339446⟩,⟨2679,8791067⟩,⟨3627,9333947⟩,⟨4893,10138800⟩,⟨4936,10168160⟩,⟨5345,10191262⟩,⟨5949,10327846⟩,⟨6553,10554942⟩,⟨7359,10960274⟩,⟨7962,11320553⟩,⟨8768,11858958⟩,⟨9573,12446455⟩,⟨10648,13288788⟩,⟨12057,14465320⟩,⟨13936,16121785⟩,⟨15815,17845230⟩,⟨18322,20212985⟩,⟨20964,22764177⟩,⟨24488,26224528⟩,⟨28011,29726713⟩,⟨32710,34440536⟩,⟨36233,37996184⟩,⟨40932,42758356⟩,⟨42498,44356310⟩,⟨51896,54034638⟩]
theorem card_Vale6x9k1 : Card 9 6 104000 51896 842754 1855 2901102604993694086815 := by
  have hp : pageMix 9 6 104000 51896 842754 1855 1019 8165758 ns_Vale6x9k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x9k1_0 : Coverage 9 6 104000 51896 51896 51896 6 6 842754 1855 2901102604993694086815 2294080 2674861 0 6 :=
  agree (xs:=[⟨101304,1855,2341676,4514381992886827015,0⟩,⟨101800,1855,2389274,4568277040334521037,0⟩,⟨103018,1871,2484469,4678777039185816992,0⟩,⟨103781,1855,2579664,4789404694691379070,0⟩,⟨104772,1855,2674860,4901355193006294644,0⟩]) (by decide +kernel)

theorem edge_Vale6x9k1 : Coverage 9 6 104000 51896 51896 51896 6 6 842754 1855 2901102604993694086815 2294080 2674861 0 6 :=
  pass_Vale6x9k1_0
end Pine71.Bevel
end UnitVale6x9

section UnitVale6x10
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x10k0 : List Node := [⟨1746,8418423⟩,⟨2704,8874167⟩,⟨3661,9422073⟩,⟨4939,10234408⟩,⟨4983,10264980⟩,⟨5353,10282096⟩,⟨5907,10396233⟩,⟨6460,10589100⟩,⟨7199,10938308⟩,⟨8490,11722695⟩,⟨9228,12240611⟩,⟨10213,12987202⟩,⟨11504,14036172⟩,⟨13227,15522614⟩,⟨14949,17075344⟩,⟨17246,19215911⟩,⟨19667,21529496⟩,⟨22897,24675888⟩,⟨26126,27866180⟩,⟨30432,32165538⟩,⟨34737,36497689⟩,⟨37197,38983840⟩,⟨40479,42309774⟩,⟨42632,44496167⟩,⟨48015,50038604⟩]
theorem card_Vale6x10k0 : Card 10 6 104000 48015 814885 1887 2412781902172932430624 := by
  have hp : pageMix 10 6 104000 48015 814885 1887 1028 8243299 ns_Vale6x10k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x10k0_0 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2412781902172932430624 2011200 2251668 0 6 :=
  agree (xs:=[⟨98300,1887,2017527,3537465758604968515,0⟩,⟨98367,1887,2023855,3543367760315146666,0⟩,⟨98446,1888,2030183,3549343899107069968,0⟩,⟨98525,1889,2036511,3555333500701440861,0⟩,⟨98670,1890,2049167,3567185719846264071,0⟩,⟨98828,1892,2061824,3579164921466101814,0⟩,⟨98975,1893,2074480,3591250769127445162,0⟩,⟨99133,1895,2087136,3603264164315983991,0⟩,⟨99292,1897,2099792,3615384361701945988,0⟩,⟨99305,1887,2112449,3627341784822993951,0⟩,⟨99439,1887,2125105,3639405911293900554,0⟩,⟨99573,1887,2137761,3651486848807335327,0⟩,⟨99707,1887,2150417,3663584547133471166,0⟩,⟨99841,1887,2163074,3675698955720063031,0⟩,⟨99975,1887,2175730,3687830023692447946,0⟩,⟨100109,1887,2188386,3699977699853544999,0⟩,⟨100243,1887,2201042,3712141932683855342,0⟩,⟨100377,1887,2213699,3724322670341462191,0⟩,⟨100511,1887,2226355,3736519860662030826,0⟩,⟨100645,1887,2239011,3748733451158808591,0⟩,⟨100779,1887,2251667,3760963389022624894,0⟩]) (by decide +kernel)

private theorem pass_Vale6x10k0_1 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2412781902172932430624 2251668 2416200 0 6 :=
  agree (xs:=[⟨100913,1887,2264324,3773209621121891207,0⟩,⟨101047,1887,2276980,3785472094002601066,0⟩,⟨101181,1887,2289636,3797750753888330071,0⟩,⟨101315,1887,2302292,3810045546680235886,0⟩,⟨101449,1887,2314949,3822356417957058239,0⟩,⟨101583,1887,2327605,3834683312975118922,0⟩,⟨101717,1887,2340261,3847026176668321791,0⟩,⟨101851,1887,2352917,3859384953648152766,0⟩,⟨101918,1887,2359245,3865570292223481989,0⟩,⟨101985,1887,2365574,3871759588203679831,0⟩,⟨102052,1887,2371902,3877952834574501988,0⟩,⟨102119,1887,2378230,3884150024301553034,0⟩,⟨102186,1887,2384558,3890351150330286423,0⟩,⟨102253,1887,2390886,3896556205586004487,0⟩,⟨102320,1887,2397214,3902765182973858438,0⟩,⟨102382,1887,2400378,3908514291668873213,0⟩,⟨102387,1887,2403542,3908978075378848366,0⟩,⟨102421,1887,2406706,3912132381626757311,0⟩,⟨102454,1887,2409870,3915194875665823241,0⟩,⟨102488,1887,2413034,3918351162282453154,0⟩,⟨102521,1887,2416199,3921415576679480911,0⟩]) (by decide +kernel)

theorem edge_Vale6x10k0 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2412781902172932430624 2011200 2416200 0 6 :=
  (Coverage.join pass_Vale6x10k0_0 pass_Vale6x10k0_1)
private def ns_Vale6x10k1 : List Node := [⟨1792,8640571⟩,⟨2775,9108208⟩,⟨3758,9671027⟩,⟨5069,10504377⟩,⟨5114,10534840⟩,⟨5520,10556787⟩,⟨6122,10687963⟩,⟨6723,10907223⟩,⟨7526,11301075⟩,⟨8127,11652646⟩,⟨8930,12179382⟩,⟨9732,12755662⟩,⟨10802,13583097⟩,⟨12206,14742854⟩,⟨14078,16379137⟩,⟨15950,18084689⟩,⟨18448,20431610⟩,⟨21080,22962848⟩,⟨24591,26399719⟩,⟨28101,29880681⟩,⟨30107,31884219⟩,⟨32782,34567914⟩,⟨37462,39287791⟩,⟨40973,42843829⟩,⟨51896,54083281⟩]
theorem card_Vale6x10k1 : Card 10 6 104000 51896 812822 1839 3028818748045426948294 := by
  have hp : pageMix 10 6 104000 51896 812822 1839 1056 8460852 ns_Vale6x10k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x10k1_0 : Coverage 10 6 104000 51896 51896 51896 6 6 812822 1839 3028818748045426948294 2416200 2853185 0 6 :=
  agree (xs:=[⟨102761,1863,2470822,4664497332799017832,0⟩,⟨102986,1839,2525445,4727372815927572223,0⟩,⟨104113,1839,2634691,4854583778747280892,0⟩,⟨105240,1839,2743937,4982958000515574817,0⟩,⟨106367,1839,2853184,5112529688761780403,0⟩]) (by decide +kernel)

theorem edge_Vale6x10k1 : Coverage 10 6 104000 51896 51896 51896 6 6 812822 1839 3028818748045426948294 2416200 2853185 0 6 :=
  pass_Vale6x10k1_0
end Pine71.Bevel
end UnitVale6x10

section UnitGrove6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 80000
namespace Pine71.Spire.Third.Cliff
open Pine71.Bevel
theorem leg6x4r1p3q6m4h0g6x0 : Row ⟨1000000,10,28000512,20417822464000⟩ 4 6 6 345000 135206 36333 63635 1 3 3508650 5518 74469475878865100321388 true 524284 1153859 := by
  apply onRow (ss := [⟨⟨524284,1031604,0,296162,5844,215080913483454437003,10,239947742162880578,5792163362079034284,102518610134959⟩,25629652533739⟩,⟨⟨1031605,1152893,0,292923,5843,209715882681165200859,10,231432793957775341,2588337507585092421,98880565252811⟩,24720141313202⟩,⟨⟨1152894,1153791,0,292959,5844,209797838055362093247,10,231236443904994714,2563961681118589005,98796673925768⟩,24699168481441⟩,⟨⟨1153792,1153856,0,292962,5844,209802691296467776779,10,231245058083934744,2562451689822907006,98800354367370⟩,24700088591842⟩,⟨⟨1153857,1153857,0,292962,5844,209802691296467776779,10,231245058083934744,2562426989734315164,98800354367370⟩,24700088591842⟩,⟨⟨1153858,1153858,0,292962,5844,209802691296467776780,10,231245058083934744,2562402289645723321,98800354367370⟩,24700088591842⟩])
  decide +kernel
theorem leg6x4r1p3q6m4h0g6 : Row ⟨1000000,10,28000512,20417822464000⟩ 4 6 6 345000 135206 36333 63635 1 3 3508650 5518 74469475878865100321388 true 524284 1153859 := leg6x4r1p3q6m4h0g6x0
theorem grove6x4r1p3q6m4h0 : Grove ⟨1000000,10,28000512,20417822464000⟩ 4 6 345000 135206 36333 63635 1 3 3508650 5518 74469475878865100321388 524284 1153859 := Row.all leg6x4r1p3q6m4h0g6
theorem leg6x4r1p3q6m4h1g6x0 : Row ⟨1000000,14,24000512,32412418464000⟩ 4 6 6 345000 134878 36680 58429 1 3 3508650 4878 74264589038107123731677 true 1153859 1678480 := by
  apply onRow (ss := [⟨⟨1153859,1547324,0,298535,5025,233080885098037078182,14,223179712357561929,6774991070846990024,81732595284946⟩,20433148821236⟩,⟨⟨1547325,1662084,0,302163,5066,240024642760814060665,14,223043068422374689,4427370551056796167,81682553713807⟩,20420638428451⟩,⟨⟨1662085,1678479,0,302706,5074,241096196515131871673,14,222601399989339910,4084470095248262372,81520806452347⟩,20380201613086⟩])
  decide +kernel
theorem leg6x4r1p3q6m4h1g6 : Row ⟨1000000,14,24000512,32412418464000⟩ 4 6 6 345000 134878 36680 58429 1 3 3508650 4878 74264589038107123731677 true 1153859 1678480 := leg6x4r1p3q6m4h1g6x0
theorem grove6x4r1p3q6m4h1 : Grove ⟨1000000,14,24000512,32412418464000⟩ 4 6 345000 134878 36680 58429 1 3 3508650 4878 74264589038107123731677 1153859 1678480 := Row.all leg6x4r1p3q6m4h1g6
end Pine71.Spire.Third.Cliff
end UnitGrove6x4r1p3q6m4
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
def timberRate (_b _u : ℕ) := 88200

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
  decide (1030*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1030) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1030*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1030*k<y
  cap : y≤1030*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*47244) (k+1) (y-1030*k) y (y/1030)
  bend : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*hazard u) (k+1) (y-1030*k) e (y/1030)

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
  have hY : blend θ (y/1030) (y'/1030)=blend θ y y'/1030 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1030*x) (y'-1030*x') = blend θ y y'-1030*blend θ x x' := by unfold blend;ring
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
  decide (1030*k<y ∧ y≤1030*l) &&
    cutTest (fuel b u) m n (1030*m*47244) (k+1) (y-1030*k) y y &&
    cutTest (fuel b u) m n (1030*m*hazard u) (k+1) (y-1030*k) e y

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
    (hc : Cut c m n (1030*m*47244) (k+1:ℚ) (y-1030*k) y (y/1030))
    (hd : Cut c m n (1030*m*t) (k+1:ℚ) (y-1030*k) e (y/1030)) :
    Slash c m n k (1030/max 47244 ((t:ℚ)*y/e)) (y/1030) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1030-k=(y-1030*k)/1030 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1030*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1030*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1030=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1030/κ,y/1030,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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

-- In the second regime, split y / (2*k*(y-1030*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1030/2:ℚ)*t/(y*z))<c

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
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1030/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1030*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1030*i) (2*i*e) j=true) :
    Turn c m n t i (j-1030*i) e (j/1030) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1030:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1030*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1030*k<y
  cap : y≤1030*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1030*timberBoth b u a w l*47244) (k+1) (y-1030*k) (2060*k) (y/1030)
  bend : Turn (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (timberBoth b u a w l*hazard u) k (y-1030*k) e (y/1030)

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
  have hY : blend θ (y/1030) (y'/1030)=blend θ y y'/1030 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1030*x) (y'-1030*x') = blend θ y y'-1030*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2060*x) (2060*x')=2060*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2060*x by positivity) (show 0<2060*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (0<k ∧ 1030*k<y ∧ y≤1030*l) &&
    cutTest (fuel b u) m n (1030*m*47244) (k+1) (y-1030*k) (2060*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1030*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2060) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1030*k<y) (he : 0<e)
    (hc : Cut c m n (1030*m*47244) (k+1:ℚ) (y-1030*k) (2060*k) (y/1030))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1030*k) e (y/1030)) :
    SlashF c m n k (1030/max 47244 ((t:ℚ)*y/e)) (y/1030) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1030-k=(y-1030*k)/1030 := by ring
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
    ∃ κ μ τ : ℚ,47244≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1030=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47244 ((hazard u:ℚ)*y/e)
  have hk : 47244≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1030/κ,y/1030,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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
    unfold fuel at *
    unfold floorCash at hx
    split_ifs at hx <;> omega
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
      Setting B₁ H φ b u₁ 6 (clearSet H J I₀) J v₀ ((timberRate b u₁:ℚ)^2) (117790/6) := by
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
  have hy : (g.rate.c:ℚ)+1≤117790 := by exact_mod_cast g.rates.bounds.2.2.2.2.1
  have hcur' := hcur.mono (div_le_div_of_nonneg_right (by linarith : (g.rate.c:ℚ)≤117790) (by positivity))
  have h₂ : 0<∑ _z∈clearSet H J I₀,(1:ℕ) := by simpa using card_pos.mpr hh.nonempty
  have hT : B.Scene H (clearSet H J I₀) J (fun _ => 1) ((88200:ℚ)^2/(6:ℚ)^2) (117790/(6:ℚ)) :=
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
    (hd : d≤1030) (he : e≤m)
    (ht : ∀z∈clearSet H J I₀,∀ i j : ℕ,47244*j+d*i≤r → hazard u₁*j≤m →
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
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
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
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47244:ℕ)≤κ)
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

section UnitBirch6x3r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x3r1p2q5m4a0 : pathTest 5 3 6 345000 141329 3326200 5330 1753 14038912 [⟨2277,14110328⟩,⟨2976,14338458⟩,⟨4607,15115908⟩,⟨6238,16051156⟩,⟨8414,17487633⟩,⟨9013,17506143⟩,⟨9813,17646007⟩,⟨10613,17890232⟩,⟨11680,18341183⟩,⟨12479,18752459⟩,⟨13546,19378533⟩,⟨14613,20074703⟩,⟨16036,21087798⟩,⟨17902,22526857⟩,⟨20391,24585734⟩,⟨22880,26755738⟩,⟨24302,28032091⟩,⟨26199,29766942⟩,⟨29698,33040921⟩,⟨31698,34945286⟩,⟨34365,37513141⟩,⟨36365,39456146⟩,⟨39032,42065905⟩,⟨41699,44693313⟩,⟨45255,48218554⟩,⟨49921,52874012⟩,⟨56144,59122016⟩,⟨62366,65401364⟩,⟨65922,69001127⟩,⟨70664,73811360⟩]=true := by decide +kernel
theorem leaf6x3r1p2q5m4a0q5 : Settle 5 3 6 1 2 5 345000 141329 37021 61478 3326200 5330 74884728709970329510255 := by
  apply settle lane6x3r1p2q5m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x3r1p2q5m4

section UnitBirch6x3r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x3r1p3q6m4a0 : pathTest 5 3 6 345000 142847 3391060 5335 1772 14199814 [⟨2302,14271781⟩,⟨3009,14502352⟩,⟨4659,15288713⟩,⟨6309,16234807⟩,⟨8510,17688051⟩,⟨9116,17706728⟩,⟨9924,17847865⟩,⟨10732,18094301⟩,⟨11811,18549999⟩,⟨12619,18965703⟩,⟨13697,19597965⟩,⟨14775,20301030⟩,⟨16213,21324438⟩,⟨18099,22778490⟩,⟨20615,24859223⟩,⟨23130,27051494⟩,⟨24567,28341102⟩,⟨26485,30094915⟩,⟨30022,33404086⟩,⟨32043,35328270⟩,⟨34738,37922872⟩,⟨36759,39886133⟩,⟨39454,42523116⟩,⟨42149,45177951⟩,⟨45744,48741671⟩,⟨50460,53446819⟩,⟨56749,59760870⟩,⟨63037,66106646⟩,⟨66631,69744789⟩,⟨71423,74605637⟩]=true := by decide +kernel
theorem leaf6x3r1p3q6m4a0q6 : Settle 5 3 6 1 3 6 345000 142847 37419 71366 3391060 5335 81426379547083681169459 := by
  apply settle lane6x3r1p3q6m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x3r1p3q6m4

section UnitBirch6x4r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x4r1p2q5m4a0 : pathTest 5 4 6 345000 134826 3440230 5554 1779 14234980 [⟨2311,14307909⟩,⟨3021,14540006⟩,⟨3730,14849407⟩,⟨4677,15329891⟩,⟨6333,16279819⟩,⟨8542,17730832⟩,⟨9114,17747680⟩,⟨9877,17874406⟩,⟨10639,18096429⟩,⟨11657,18509335⟩,⟨12419,18887553⟩,⟨13437,19465853⟩,⟨14454,20110712⟩,⟨15811,21053023⟩,⟨17591,22397118⟩,⟨19965,24327338⟩,⟨22339,26368363⟩,⟨23695,27570941⟩,⟨25505,29208661⟩,⟨28842,32303284⟩,⟨30749,34105438⟩,⟨33293,36538695⟩,⟨37744,40856986⟩,⟨40287,43350726⟩,⟨43679,46699890⟩,⟨48130,51125735⟩,⟨54065,57067990⟩,⟨59999,63043127⟩,⟨63390,66469173⟩,⟨67913,71049309⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a0q5 : Settle 5 4 6 1 2 5 345000 134826 35967 59465 3440230 5554 69897296345663719317973 := by
  apply settle lane6x4r1p2q5m4a0 <;> decide +kernel
theorem lane6x4r1p2q5m4a1 : pathTest 5 4 6 345000 134308 3508650 4927 1793 14366516 [⟨2329,14439306⟩,⟨3044,14672425⟩,⟨3759,14984029⟩,⟨4714,15468196⟩,⟨6383,16425080⟩,⟨8610,17895064⟩,⟨9174,17909448⟩,⟨9926,18029807⟩,⟨10678,18243381⟩,⟨11682,18642548⟩,⟨12434,19009624⟩,⟨13437,19571241⟩,⟨14440,20199331⟩,⟨15778,21118553⟩,⟨17533,22431974⟩,⟨19874,24321647⟩,⟨22214,26321738⟩,⟨23552,27502436⟩,⟨25336,29109496⟩,⟨28627,32150181⟩,⟨30508,33922230⟩,⟨33016,36314506⟩,⟨37405,40563020⟩,⟨39913,43017776⟩,⟨43258,46315071⟩,⟨47647,50673152⟩,⟨53499,56525582⟩,⟨59351,62412657⟩,⟨62695,65788508⟩,⟨67154,70300614⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a1q5 : Settle 5 4 6 1 2 5 345000 134308 36263 59767 3508650 4927 69937208222333192339162 := by
  apply settle lane6x4r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x4r1p2q5m4

section UnitBirch6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x4r1p3q6m4a0 : pathTest 5 4 6 345000 135206 3508650 5518 1797 14382903 [⟨2334,14456342⟩,⟨3051,14690546⟩,⟨3768,15003348⟩,⟨4725,15488858⟩,⟨6399,16449089⟩,⟨8631,17915037⟩,⟨9204,17931636⟩,⟨9968,18057408⟩,⟨10732,18278411⟩,⟨11751,18689175⟩,⟨12515,19066333⟩,⟨13534,19642428⟩,⟨14553,20285817⟩,⟨15913,21226758⟩,⟨17696,22568972⟩,⟨20074,24497565⟩,⟨22452,26537830⟩,⟨23811,27740941⟩,⟨25623,29377893⟩,⟨28966,32473979⟩,⟨30877,34277898⟩,⟨33425,36712594⟩,⟨37883,41034154⟩,⟨40430,43530103⟩,⟨43828,46883180⟩,⟨48286,51313730⟩,⟨54231,57263512⟩,⟨60176,63247695⟩,⟨63573,66678802⟩,⟨68103,71264835⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a0q6 : Settle 5 4 6 1 3 6 345000 135206 36333 63635 3508650 5518 74469475878865100321388 := by
  apply settle lane6x4r1p3q6m4a0 <;> decide +kernel
theorem lane6x4r1p3q6m4a1 : pathTest 5 4 6 345000 134878 3508650 4878 1794 14376920 [⟨2330,14449597⟩,⟨3046,14682970⟩,⟨3762,14995012⟩,⟨4717,15479176⟩,⟨6388,16437203⟩,⟨8616,17908035⟩,⟨9182,17922539⟩,⟨9938,18043958⟩,⟨10694,18259387⟩,⟨11702,18661282⟩,⟨12458,19031221⟩,⟨13466,19596905⟩,⟨14474,20229389⟩,⟨15818,21154340⟩,⟨17582,22476447⟩,⟨19934,24377311⟩,⟨22286,26389660⟩,⟨23630,27576673⟩,⟨25422,29192165⟩,⟨28729,32249575⟩,⟨30619,34031062⟩,⟨33139,36435923⟩,⟨37549,40706443⟩,⟨40069,43173759⟩,⟨43429,46486794⟩,⟨47839,50866793⟩,⟨53719,56748400⟩,⟨59599,62664606⟩,⟨62959,66057086⟩,⟨67439,70591007⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a1q6 : Settle 5 4 6 1 3 6 345000 134878 36680 58429 3508650 4878 74264589038107123731677 := by
  apply settle lane6x4r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x4r1p3q6m4

section UnitBirch6x5r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x5r1p2q5m4a0 : pathTest 5 5 6 345000 135396 3391060 5581 1872 14971942 [⟨2431,15048708⟩,⟨3178,15292922⟩,⟨3924,15618473⟩,⟨4920,16123799⟩,⟨6662,17122996⟩,⟨8985,18648007⟩,⟨9555,18663029⟩,⟨10316,18782631⟩,⟨11077,18994548⟩,⟨12092,19390650⟩,⟨12852,19755315⟩,⟨13867,20314850⟩,⟨14881,20941006⟩,⟨16235,21859789⟩,⟨18010,23174192⟩,⟨20378,25068983⟩,⟨22745,27077664⟩,⟨24098,28264190⟩,⟨25903,29881160⟩,⟨29232,32942598⟩,⟨31134,34727322⟩,⟨33671,37138800⟩,⟨38110,41423204⟩,⟨40646,43899272⟩,⟨44029,47226849⟩,⟨48468,51626513⟩,⟨54387,57537046⟩,⟨60306,63484222⟩,⟨63688,66894824⟩,⟨68198,71454240⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a0q5 : Settle 5 5 6 1 2 5 345000 135396 36561 60696 3391060 5581 74767457471423819367435 := by
  apply settle lane6x5r1p2q5m4a0 <;> decide +kernel
theorem lane6x5r1p2q5m4a1 : pathTest 5 5 6 345000 132221 3440230 4869 1874 15014628 [⟨2434,15090663⟩,⟨3182,15334533⟩,⟨3929,15660072⟩,⟨4927,16165987⟩,⟨6671,17165752⟩,⟨8998,18701625⟩,⟨9548,18713338⟩,⟨10282,18822363⟩,⟨11016,19018590⟩,⟨11995,19388282⟩,⟨12728,19730279⟩,⟨13707,20256939⟩,⟨14685,20848142⟩,⟨15991,21718173⟩,⟨17703,22966403⟩,⟨19987,24770974⟩,⟨22270,26688528⟩,⟨23575,27822854⟩,⟨25315,29369333⟩,⟨28525,32301789⟩,⟨30360,34013979⟩,⟨32807,36328431⟩,⟨37088,40443382⟩,⟨39535,42824302⟩,⟨42798,46024147⟩,⟨47079,50256316⟩,⟨52788,55945122⟩,⟨58497,61671435⟩,⟨61759,64956145⟩,⟨66110,69349013⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a1q5 : Settle 5 5 6 1 2 5 345000 132221 36592 59790 3440230 4869 71171275705108234649352 := by
  apply settle lane6x5r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x5r1p2q5m4

section UnitBirch6x5r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x5r1p3q6m4a0 : pathTest 5 5 6 345000 135965 3440230 5561 1886 15091943 [⟨2450,15169206⟩,⟨3203,15415307⟩,⟨3955,15743437⟩,⟨4959,16252791⟩,⟨6715,17259985⟩,⟨9057,18797443⟩,⟨9629,18812363⟩,⟨10393,18931888⟩,⟨11156,19143535⟩,⟨12175,19539862⟩,⟨12938,19904919⟩,⟨13957,20465256⟩,⟨14975,21092514⟩,⟨16333,22012238⟩,⟨18115,23329653⟩,⟨20491,25228277⟩,⟨22867,27242368⟩,⟨24224,28431263⟩,⟨26035,30052211⟩,⟨29376,33122455⟩,⟨31285,34912646⟩,⟨33831,37331372⟩,⟨38286,41629288⟩,⟨40831,44113205⟩,⟨44226,47451480⟩,⟨48681,51865761⟩,⟨54621,57795894⟩,⟨60561,63763045⟩,⟨63955,67185193⟩,⟨68482,71761134⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a0q6 : Settle 5 5 6 1 3 6 345000 135965 36713 64154 3440230 5561 79427888910330924609076 := by
  apply settle lane6x5r1p3q6m4a0 <;> decide +kernel
theorem lane6x5r1p3q6m4a1 : pathTest 5 5 6 345000 132221 3440230 4779 1874 15014628 [⟨2434,15090663⟩,⟨3182,15334533⟩,⟨3929,15660072⟩,⟨4927,16165987⟩,⟨6671,17165752⟩,⟨8998,18701625⟩,⟨9548,18713338⟩,⟨10282,18822363⟩,⟨11016,19018590⟩,⟨11995,19388282⟩,⟨12728,19730279⟩,⟨13707,20256939⟩,⟨14685,20848142⟩,⟨15991,21718173⟩,⟨17703,22966403⟩,⟨19987,24770974⟩,⟨22270,26688528⟩,⟨23575,27822854⟩,⟨25315,29369333⟩,⟨28525,32301789⟩,⟨30360,34013979⟩,⟨32807,36328431⟩,⟨37088,40443382⟩,⟨39535,42824302⟩,⟨42798,46024147⟩,⟨47079,50256316⟩,⟨52788,55945122⟩,⟨58497,61671435⟩,⟨61759,64956145⟩,⟨66110,69349013⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a1q6 : Settle 5 5 6 1 3 6 345000 132221 36334 54581 3440230 4779 74104549252533924558719 := by
  apply settle lane6x5r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x5r1p3q6m4

section UnitBirch6x6r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x6r1p2q5m4a0 : pathTest 5 6 6 345000 135257 3508650 5337 1871 14993230 [⟨2430,15069020⟩,⟨3177,15312461⟩,⟨3923,15637496⟩,⟨4919,16142307⟩,⟨6661,17140791⟩,⟨8985,18674524⟩,⟨9549,18687429⟩,⟨10303,18802798⟩,⟨11056,19009051⟩,⟨12062,19396915⟩,⟨12815,19754755⟩,⟨13820,20304298⟩,⟨14825,20920655⟩,⟨16165,21824673⟩,⟨17923,23120239⟩,⟨20268,24989413⟩,⟨22613,26973315⟩,⟨23953,28145369⟩,⟨25740,29742508⟩,⟨29037,32768657⟩,⟨30921,34533617⟩,⟨33433,36917933⟩,⟨37829,41155836⟩,⟨40341,43606052⟩,⟨43692,46899321⟩,⟨48088,51253198⟩,⟨53950,57103329⟩,⟨59812,62990385⟩,⟨63161,66366304⟩,⟨67628,70880578⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a0q5 : Settle 5 6 6 1 2 5 345000 135257 36519 60839 3508650 5337 76918660261316777630259 := by
  apply settle lane6x6r1p2q5m4a0 <;> decide +kernel
theorem lane6x6r1p2q5m4a1 : pathTest 5 6 6 345000 133170 3577067 4723 1884 15092719 [⟨2447,15169220⟩,⟨3198,15414030⟩,⟨3949,15741234⟩,⟨4952,16249595⟩,⟨6705,17254381⟩,⟨9044,18798402⟩,⟨9598,18810200⟩,⟨10337,18920114⟩,⟨11076,19117915⟩,⟨12063,19491100⟩,⟨12802,19836352⟩,⟨13788,20367424⟩,⟨14774,20964123⟩,⟨16089,21841009⟩,⟨17814,23099758⟩,⟨20115,24919023⟩,⟨22416,26852824⟩,⟨23730,27995557⟩,⟨25484,29555193⟩,⟨28718,32510736⟩,⟨30566,34235631⟩,⟨33032,36568740⟩,⟨37346,40716445⟩,⟨39811,43115387⟩,⟨43098,46339365⟩,⟨47411,50603840⟩,⟨53163,56336241⟩,⟨58915,62106299⟩,⟨62202,65416490⟩,⟨66585,69842031⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a1q5 : Settle 5 6 6 1 2 5 345000 133170 37288 60459 3577067 4723 75027982382565547063235 := by
  apply settle lane6x6r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x6r1p2q5m4

section UnitBirch6x6r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x6r1p3q6m4a0 : pathTest 5 6 6 345000 135637 3577067 5303 1890 15147282 [⟨2455,15223855⟩,⟨3210,15469927⟩,⟨3964,15798485⟩,⟨4970,16308396⟩,⟨6730,17317224⟩,⟨9077,18866364⟩,⟨9642,18878970⟩,⟨10397,18993375⟩,⟨11152,19198604⟩,⟨12159,19584356⟩,⟨12913,19940621⟩,⟨13920,20488474⟩,⟨14926,21102690⟩,⟨16269,22005207⟩,⟨18030,23298731⟩,⟨20379,25166056⟩,⟨22728,27148979⟩,⟨24070,28320554⟩,⟨25860,29917665⟩,⟨29162,32944076⟩,⟨31049,34709701⟩,⟨33566,37096216⟩,⟨37970,41338076⟩,⟨40486,43790366⟩,⟨43842,47086395⟩,⟨48245,51444780⟩,⟨54117,57302212⟩,⟨59988,63196108⟩,⟨63343,66576986⟩,⟨67818,71098051⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a0q6 : Settle 5 6 6 1 3 6 345000 135637 36622 60603 3577067 5303 81603763378632353708307 := by
  apply settle lane6x6r1p3q6m4a0 <;> decide +kernel
theorem lane6x6r1p3q6m4a1 : pathTest 5 6 6 345000 134119 3577067 4647 1887 15113731 [⟨2451,15190482⟩,⟨3203,15435705⟩,⟨3955,15763387⟩,⟨4959,16272276⟩,⟨6715,17278807⟩,⟨9057,18824563⟩,⟨9615,18836686⟩,⟨10361,18948509⟩,⟨11106,19149204⟩,⟨12100,19526994⟩,⟨12845,19876593⟩,⟨13839,20414083⟩,⟨14833,21017719⟩,⟨16159,21904646⟩,⟨17898,23176923⟩,⟨20217,25014338⟩,⟨22536,26966648⟩,⟨23861,28120675⟩,⟨25629,29694866⟩,⟨28890,32678461⟩,⟨30753,34419036⟩,⟨33238,36772116⟩,⟨37586,40955451⟩,⟨40070,43374313⟩,⟨43384,46626455⟩,⟨47732,50927434⟩,⟨53530,56707775⟩,⟨59328,62525700⟩,⟨62641,65862927⟩,⟨67059,70324822⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a1q6 : Settle 5 6 6 1 3 6 345000 134119 35830 53782 3577067 4647 78678998183653217327690 := by
  apply settle lane6x6r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x6r1p3q6m4

section UnitBirch6x7r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x7r1p2q5m4a0 : pathTest 5 7 6 345000 133313 3912300 5116 1802 14422754 [⟨2341,14496494⟩,⟨3060,14731340⟩,⟨3779,15044942⟩,⟨4739,15531854⟩,⟨6417,16494135⟩,⟨8655,17963094⟩,⟨9217,17978702⟩,⟨9968,18099694⟩,⟨10718,18312825⟩,⟨11719,18710235⟩,⟨12469,19075576⟩,⟨13470,19634846⟩,⟨14471,20260349⟩,⟨15806,21175679⟩,⟨17557,22483747⟩,⟨19892,24365641⟩,⟨22227,26358841⟩,⟨23561,27534652⟩,⟨25341,29136442⟩,⟨28624,32167056⟩,⟨30500,33933057⟩,⟨33003,36318969⟩,⟨37381,40554476⟩,⟨39883,43002206⟩,⟨43220,46290256⟩,⟨47598,50635884⟩,⟨53436,56472620⟩,⟨59274,62344222⟩,⟨62610,65711309⟩,⟨67059,70212479⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a0q5 : Settle 5 7 6 1 2 5 345000 133313 38453 61375 3912300 5116 77087527896151549880243 := by
  apply settle lane6x7r1p2q5m4a0 <;> decide +kernel
theorem lane6x7r1p2q5m4a1 : pathTest 5 7 6 345000 135447 3912300 4624 1807 14477311 [⟨2347,14550640⟩,⟨3068,14785661⟩,⟨3788,15099352⟩,⟨4750,15586894⟩,⟨6432,16550927⟩,⟨8675,18031562⟩,⟨9243,18045940⟩,⟨10002,18167333⟩,⟨10761,18382940⟩,⟨11773,18785398⟩,⟨12531,19155474⟩,⟨13543,19722251⟩,⟨14555,20356142⟩,⟨15905,21283868⟩,⟨17675,22608865⟩,⟨20036,24515118⟩,⟨22397,26533574⟩,⟨23746,27724201⟩,⟨25545,29345042⟩,⟨28864,32412034⟩,⟨30761,34199377⟩,⟨33291,36612909⟩,⟨37718,40898626⟩,⟨40247,43374145⟩,⟨43621,46700275⟩,⟨48047,51095379⟩,⟨53950,56999132⟩,⟨59852,62936775⟩,⟨63225,66342036⟩,⟨67723,70893769⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a1q5 : Settle 5 7 6 1 2 5 345000 135447 38839 61899 3912300 4624 80188958459219190580918 := by
  apply settle lane6x7r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x7r1p2q5m4

section UnitBirch6x7r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x7r1p3q6m4a0 : pathTest 5 7 6 345000 133739 3988590 5050 1819 14573906 [⟨2362,14647563⟩,⟨3088,14884122⟩,⟨3814,15200429⟩,⟨4782,15691039⟩,⟨6475,16661379⟩,⟨8733,18151801⟩,⟨9293,18165274⟩,⟨10040,18282042⟩,⟨10787,18490223⟩,⟨11783,18879875⟩,⟨12530,19239399⟩,⟨13526,19790204⟩,⟨14522,20407141⟩,⟨15851,21311569⟩,⟨17594,22605629⟩,⟨19919,24470190⟩,⟨22243,26446125⟩,⟨23571,27612671⟩,⟨25343,29202466⟩,⟨28611,32211663⟩,⟨30478,33965472⟩,⟨32969,36335538⟩,⟨37327,40545217⟩,⟨39817,42978068⟩,⟨43139,46247656⟩,⟨47497,50569313⟩,⟨53309,56375528⟩,⟨59120,62216276⟩,⟨62441,65566399⟩,⟨66869,70044154⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a0q6 : Settle 5 7 6 1 3 6 345000 133739 36404 56855 3988590 5050 80281098960676974700570 := by
  apply settle lane6x7r1p3q6m4a0 <;> decide +kernel
theorem lane6x7r1p3q6m4a1 : pathTest 5 7 6 345000 135447 3988590 4537 1824 14617980 [⟨2369,14691824⟩,⟨3097,14929001⟩,⟨3825,15246146⟩,⟨4796,15738246⟩,⟨6494,16711419⟩,⟨8760,18206683⟩,⟨9327,18220726⟩,⟨10085,18340608⟩,⟨10842,18553599⟩,⟨11853,18952367⟩,⟨12610,19319330⟩,⟨13621,19882005⟩,⟨14631,20511154⟩,⟨15979,21433029⟩,⟨17746,22750352⟩,⟨20104,24647783⟩,⟨22462,26658176⟩,⟨23809,27844247⟩,⟨25606,29459907⟩,⟨28921,32517849⟩,⟨30815,34299725⟩,⟨33341,36706302⟩,⟨37761,40980603⟩,⟨40287,43450931⟩,⟨43656,46769484⟩,⟨48076,51155659⟩,⟨53970,57047136⟩,⟨59864,62974048⟩,⟨63232,66372937⟩,⟨67723,70916009⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a1q6 : Settle 5 7 6 1 3 6 345000 135447 36185 54314 3988590 4537 82385935118903596697810 := by
  apply settle lane6x7r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x7r1p3q6m4

section UnitBirch6x8r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x8r1p2q5m4a0 : pathTest 5 8 6 345000 133170 3781183 4924 1900 15221876 [⟨2468,15299022⟩,⟨3226,15546089⟩,⟨3983,15875855⟩,⟨4994,16388142⟩,⟨6762,17401283⟩,⟨9121,18958092⟩,⟨9674,18969553⟩,⟨10413,19078318⟩,⟨11151,19274191⟩,⟨12136,19643858⟩,⟨12874,19986363⟩,⟨13859,20513787⟩,⟨14843,21106180⟩,⟨16157,21978412⟩,⟨17879,23230115⟩,⟨20177,25041209⟩,⟨22475,26967458⟩,⟨23788,28106760⟩,⟨25539,29660615⟩,⟨28770,32608456⟩,⟨30616,34329037⟩,⟨33078,36655449⟩,⟨37386,40793064⟩,⟨39847,43186006⟩,⟨43130,46403577⟩,⟨47438,50660321⟩,⟨53182,56381673⟩,⟨58926,62141179⟩,⟨62208,65445083⟩,⟨66585,69863075⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a0q5 : Settle 5 8 6 1 2 5 345000 133170 36855 60619 3781183 4924 79303737225280111071850 := by
  apply settle lane6x8r1p2q5m4a0 <;> decide +kernel
theorem lane6x8r1p2q5m4a1 : pathTest 5 8 6 345000 136965 3781183 4501 1914 15337644 [⟨2486,15415190⟩,⟨3250,15664114⟩,⟨4013,15996463⟩,⟨5032,16512798⟩,⟨6814,17533989⟩,⟨9191,19102289⟩,⟨9762,19115021⟩,⟨10524,19230228⟩,⟨11286,19436868⟩,⟨12302,19825191⟩,⟨13064,20184523⟩,⟨14080,20736302⟩,⟨15096,21355653⟩,⟨16451,22264976⟩,⟨18228,23568676⟩,⟨20599,25451605⟩,⟨22969,27450611⟩,⟨24324,28632694⟩,⟨26131,30243962⟩,⟨29464,33297190⟩,⟨31369,35078874⟩,⟨33909,37486267⟩,⟨38354,41766244⟩,⟨40894,44241261⟩,⟨44281,47566957⟩,⟨48725,51965053⟩,⟨54652,57876387⟩,⟨60579,63825719⟩,⟨63966,67238460⟩,⟨68482,71800490⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a1q5 : Settle 5 8 6 1 2 5 345000 136965 39720 62593 3781183 4501 86639068243922009247646 := by
  apply settle lane6x8r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x8r1p2q5m4

section UnitBirch6x8r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x8r1p3q6m4a0 : pathTest 5 8 6 345000 136074 3836010 4881 1919 15421333 [⟨2492,15497473⟩,⟨3258,15745756⟩,⟨4023,16078115⟩,⟨5045,16595126⟩,⟨6832,17618040⟩,⟨9215,19207597⟩,⟨9775,19216117⟩,⟨10522,19322560⟩,⟨11269,19517867⟩,⟨12265,19888393⟩,⟨13012,20233011⟩,⟨14008,20763980⟩,⟨15004,21361620⟩,⟨16332,22240931⟩,⟨18075,23505554⟩,⟨20399,25334743⟩,⟨22723,27280922⟩,⟨24051,28432349⟩,⟨25823,30003821⟩,⟨29091,32983908⟩,⟨30958,34723354⟩,⟨33449,37076360⟩,⟨37806,41259904⟩,⟨40296,43680514⟩,⟨43617,46934726⟩,⟨47974,51239231⟩,⟨53785,57026619⟩,⟨59596,62852755⟩,⟨62916,66194648⟩,⟨67344,70663808⟩,⟨68037,71364333⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a0q6 : Settle 5 8 6 1 3 6 345000 136074 36285 54431 3836010 4881 87249471782584765746381 := by
  apply settle lane6x8r1p3q6m4a0 <;> decide +kernel
theorem lane6x8r1p3q6m4a1 : pathTest 5 8 6 345000 138483 3836010 4458 1934 15495013 [⟨2512,15573471⟩,⟨3284,15825084⟩,⟨4055,16160974⟩,⟨5084,16682413⟩,⟨6884,17713930⟩,⟨9285,19298266⟩,⟨9862,19311105⟩,⟨10633,19427728⟩,⟨11403,19636658⟩,⟨12431,20029790⟩,⟨13201,20393090⟩,⟨14228,20951084⟩,⟨15255,21577367⟩,⟨16626,22497749⟩,⟨18423,23816558⟩,⟨20821,25721472⟩,⟨23218,27743743⟩,⟨24588,28939166⟩,⟨26415,30568573⟩,⟨29786,33657102⟩,⟨31712,35458671⟩,⟨34281,37893842⟩,⟨38775,42221430⟩,⟨41343,44723937⟩,⟨44769,48088170⟩,⟨49263,52536028⟩,⟨55257,58514495⟩,⟨61250,64530331⟩,⟨64674,67980477⟩,⟨69241,72594174⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a1q6 : Settle 5 8 6 1 3 6 345000 138483 36996 55532 3836010 4458 91628843221827707881744 := by
  apply settle lane6x8r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x8r1p3q6m4

section UnitBirch6x9r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x9r1p2q5m4a0 : pathTest 5 9 6 345000 139257 3691100 4993 1985 16044385 [⟨2579,16120260⟩,⟨3371,16374521⟩,⟨4163,16716926⟩,⟨5219,17249411⟩,⟨7067,18304756⟩,⟨9531,19985910⟩,⟨10090,19986508⟩,⟨10837,20080814⟩,⟨11583,20262833⟩,⟨12579,20615565⟩,⟨13325,20946543⟩,⟨14321,21460472⟩,⟨15316,22041339⟩,⟨16644,22900535⟩,⟨18386,24140621⟩,⟨20709,25941404⟩,⟨23032,27863183⟩,⟨24359,29001822⟩,⟨26130,30557985⟩,⟨29396,33513393⟩,⟨31262,35240650⟩,⟨33751,37578410⟩,⟨38106,41740346⟩,⟨40595,44150423⟩,⟨43914,47391445⟩,⟨48269,51681374⟩,⟨54077,57451884⟩,⟨59884,63262629⟩,⟨63202,66596883⟩,⟨67628,71057328⟩,⟨69628,73077006⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a0q5 : Settle 5 9 6 1 2 5 345000 139257 39552 63407 3691100 4993 93873035343196817697707 := by
  apply settle lane6x9r1p2q5m4a0 <;> decide +kernel
theorem lane6x9r1p2q5m4a1 : pathTest 5 9 6 345000 137914 3691100 4800 1997 15998127 [⟨2594,16079219⟩,⟨3390,16338609⟩,⟨4186,16685291⟩,⟨5249,17223867⟩,⟨7107,18288488⟩,⟨9586,19924240⟩,⟨10158,19935587⟩,⟨10921,20045852⟩,⟨11683,20245015⟩,⟨12701,20622083⟩,⟨13463,20971668⟩,⟨14481,21511191⟩,⟨15498,22117934⟩,⟨16855,23011586⟩,⟨18635,24296732⟩,⟨21009,26157338⟩,⟨23383,28138221⟩,⟨24739,29310180⟩,⟨26549,30910723⟩,⟨29886,33946202⟩,⟨31793,35719126⟩,⟨34337,38117641⟩,⟨38788,42384629⟩,⟨41331,44853414⟩,⟨44723,48173230⟩,⟨49174,52566113⟩,⟨55109,58472005⟩,⟨61043,64417333⟩,⟨64434,67828641⟩,⟨68957,72391231⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a1q5 : Settle 5 9 6 1 2 5 345000 137914 40712 63027 3691100 4800 92211994866547880565980 := by
  apply settle lane6x9r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x9r1p2q5m4

section UnitBirch6x9r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x9r1p3q6m4a0 : pathTest 5 9 6 345000 141165 3708860 4968 1997 16148524 [⟨2594,16224472⟩,⟨3391,16480063⟩,⟨4187,16824003⟩,⟨5250,17359828⟩,⟨7109,18421228⟩,⟨9589,20115860⟩,⟨10156,20116259⟩,⟨10913,20212221⟩,⟨11669,20397549⟩,⟨12679,20756883⟩,⟨13435,21093736⟩,⟨14445,21616943⟩,⟨15454,22208106⟩,⟨16800,23081748⟩,⟨18565,24341665⟩,⟨20920,26171437⟩,⟨23275,28123401⟩,⟨24620,29279403⟩,⟨26415,30859000⟩,⟨29726,33858913⟩,⟨31618,35612132⟩,⟨34141,37984097⟩,⟨38556,42206761⟩,⟨41079,44651422⟩,⟨44443,47938348⟩,⟨48858,52289596⟩,⟨54745,58141055⟩,⟨60632,64033878⟩,⟨63996,67415364⟩,⟨68482,71937478⟩,⟨70582,74058698⟩]=true := by decide +kernel
theorem leaf6x9r1p3q6m4a0q6 : Settle 5 9 6 1 3 6 345000 141165 39283 58928 3708860 4968 102126925718681702356478 := by
  apply settle lane6x9r1p3q6m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x9r1p3q6m4

section UnitBirch6x10r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x10r1p2q5m4a0 : pathTest 5 10 6 345000 141534 3577067 4876 2063 16676469 [⟨2679,16754937⟩,⟨3502,17018855⟩,⟨4324,17373997⟩,⟨5422,17927419⟩,⟨7342,19023576⟩,⟨9902,20772956⟩,⟨11225,20864138⟩,⟨11981,21043589⟩,⟨12990,21393052⟩,⟨13746,21722119⟩,⟨14755,22234093⟩,⟨15763,22813941⟩,⟨17109,23673684⟩,⟨18874,24916554⟩,⟨21228,26725112⟩,⟨23581,28657485⟩,⟨24926,29804258⟩,⟨26720,31371711⟩,⟨30029,34351709⟩,⟨31920,36094982⟩,⟨34442,38455232⟩,⟨36333,40246765⟩,⟨38855,42659961⟩,⟨41377,45095811⟩,⟨44740,48372506⟩,⟨49153,52711344⟩,⟨55037,58548246⟩,⟨60921,64428529⟩,⟨64283,67803275⟩,⟨68767,72317730⟩,⟨70767,74335580⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a0q5 : Settle 5 10 6 1 2 5 345000 141534 40637 64605 3577067 4876 102298839895589895004094 := by
  apply settle lane6x10r1p2q5m4a0 <;> decide +kernel
theorem lane6x10r1p2q5m4a1 : pathTest 5 10 6 345000 142658 3619122 4752 2099 16816789 [⟨2726,16901830⟩,⟨3563,17174448⟩,⟨4400,17538914⟩,⟨5517,18104764⟩,⟨7470,19223672⟩,⟨10076,20943235⟩,⟨11453,21065602⟩,⟨12240,21267831⟩,⟨13290,21651190⟩,⟨14076,22007231⟩,⟨15126,22557434⟩,⟨16176,23177618⟩,⟨17576,24091540⟩,⟨19412,25407218⟩,⟨21861,27314725⟩,⟨24310,29347790⟩,⟨25709,30551576⟩,⟨27576,32196006⟩,⟨31020,35318382⟩,⟨32988,37142840⟩,⟨35612,39610602⟩,⟨37580,41483141⟩,⟨40204,44003575⟩,⟨42828,46546507⟩,⟨46327,49965749⟩,⟨50919,54491818⟩,⟨57042,60578170⟩,⟨63165,66707415⟩,⟨66663,70223667⟩,⟨71329,74927292⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a1q5 : Settle 5 10 6 1 2 5 345000 142658 42113 65195 3619122 4752 105370341637297735873728 := by
  apply settle lane6x10r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x10r1p2q5m4

section UnitBirch6x10r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x10r1p3q6m4a0 : pathTest 5 10 6 345000 137534 3619122 4789 2075 16622176 [⟨2695,16706366⟩,⟨3523,16976176⟩,⟨4350,17336369⟩,⟨5454,17895681⟩,⟨7385,19002045⟩,⟨9960,20700761⟩,⟨11282,20814040⟩,⟨12037,21003013⟩,⟨13045,21362802⟩,⟨13800,21698061⟩,⟨14808,22216970⟩,⟨15816,22803038⟩,⟨17160,23668320⟩,⟨18923,24916787⟩,⟨21275,26730840⟩,⟨23626,28666834⟩,⟨24970,29815204⟩,⟨26762,31383688⟩,⟨30068,34365029⟩,⟨31957,36108302⟩,⟨34477,38468753⟩,⟨36366,40259716⟩,⟨38885,42671558⟩,⟨41404,45105800⟩,⟨44764,48381020⟩,⟨49172,52716483⟩,⟨55051,58550030⟩,⟨60929,64425565⟩,⟨64288,67797893⟩,⟨68767,72308002⟩]=true := by decide +kernel
theorem leaf6x10r1p3q6m4a0q6 : Settle 5 10 6 1 3 6 345000 137534 36742 55151 3619122 4789 97399106614043982913059 := by
  apply settle lane6x10r1p3q6m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x10r1p3q6m4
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
