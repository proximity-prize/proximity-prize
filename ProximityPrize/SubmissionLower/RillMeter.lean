import ProximityPrize.SubmissionLower.Arc037
import ProximityPrize.SubmissionLower.CliffWindow
import ProximityPrize.SubmissionLower.BevelRank
import ProximityPrize.SubmissionLower.BevelQuartic

set_option linter.all false
set_option Elab.async false

section UnitRillMeter
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
  decide (d≤e ∧ (i=131071*b ∨ 132120*b≤ i) ∧ max i (132120*b)≤j ∧
    e*(j+178324-131071)+j+131071*(a-b)≤m*178324) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132120*b)) 1049 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1049 &&
    rillMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.rillSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.rillCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1049) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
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


end Aster71.Bevel
end
end UnitRillMeter

section UnitBrookFlex
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
end Aster71.Bevel
end
end UnitBrookFlex

section UnitWindVault
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

noncomputable section
namespace Aster71.Bevel
variable {χ : Vault} {ξ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel
variable {χ : Vault} {ξ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
  exact Aster71.Banner.paid (l+1) a n L h δ c _ _ _ _ _ _ (count a w z q₀ L₀) (count (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (degree a w z q₀ L₀) (degree (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) (depth a w z q₀ L₀) (depth (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁))
    (poles a w z q₀ L₀) (poles (a-b) (w-u) (z-t₀) (q₀-r₀) (L₀-L₁)) h₁ h₂ h₃ h₄ h₅ h₆ hg



end Aster71.Bevel
end
noncomputable section
namespace Aster71.Bevel
variable {χ : Vault} {ξ : ℕ}
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.Bevel
end
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 24000
noncomputable section
namespace Aster71.SlopeTrim

open Aster71.Contact Aster71.Bevel Aster71.Banner MvPolynomial Finset Module
open Layers Raw Census Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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

end Aster71.SlopeTrim
end
end UnitWindVault

section UnitWindRoute
set_option autoImplicit false
set_option maxRecDepth 36000
set_option maxHeartbeats 3500000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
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
      (δ+(1049-h₀)*Z₀+L*σ) L h₀ := by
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
  edge (x.bound 0+x.lower*σ) c x.lower 0 && edge (x.charge+max x.lower (132120*b)*σ) c (max x.lower (132120*b)) 1049 &&
  edge (x.bound 0+x.upper*σ) c x.upper 0 && edge (x.charge+x.upper*σ) c x.upper 1049 &&
  wingCheck b u a w z p L₀ t r L₁ x.level x.stride (x.charge+x.upper*σ) x.order x.wage x.rebate

theorem Window.wing_sound {x : Window}
    (hx : x.wing T b u g a w z p t r l d c σ=true)
    (hh : h≤1049) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left x.stride (show L+178324-(131071+h)≤x.upper+178324-131071 by omega)
    unfold limitAt
    omega
  obtain ⟨hM,hF⟩ := ready_sound hA
  obtain ⟨hN,hG⟩ := ready_sound hB
  have lo : max x.lower ((131071+0)*b)=x.lower := max_eq_left (by omega)
  have hi' : x.lower≤(131071+0)*b ∨ 132120*b≤x.lower := by omega
  have hleft := corner_soundB hM hN hF hG h₀
  rw [←lo] at hleft
  exact ⟨he,Tilt.heightDown ha hr hh,wingCheck_sound (J:=x.upper) (σ:=σ) (δ:=x.charge) hm x.decay L h,hL,hL₀,hL₁,hw,
    Tilt.glide_from (N:=0) (σ:=σ) (R:=x.decay) (Nat.zero_le _) ha hi' hj hleft
      (corner_soundB hM hN hF hG h₁) (corner_soundB hM hN hF hG h₂) (corner_soundB hM hN hF hG h₃) hh hl hr hd⟩


end Aster71.Bevel
end
end UnitWindRoute

section UnitGroveWalk
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 18000
namespace Aster71.Spire.Third.Cliff
open Aster71.Bevel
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
end Aster71.Spire.Third.Cliff
end UnitGroveWalk

section UnitBrookReady
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
  ∀ h L g,h≤1049 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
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
  decide (d≤e ∧ (i=131071*b ∨ 132120*b≤ i) ∧ max i (132120*b)≤j ∧
    e*(j+178324-131071)+j+131071*(a-b)≤m*178324) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132120*b)) 1049 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1049 &&
    flexMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.brookSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.brookCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1049) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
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

end Aster71.Bevel
end
end UnitBrookReady

section UnitBrookStore
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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


end Aster71.Bevel
end
end UnitBrookStore

section UnitShoreMeter
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 16000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Bevel
open Aster71.Contact Koala73.Geometry.Halyard71 MvPolynomial Finset Module Koala73.Geometry Koala73.Loom Koala73.Pivot7101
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
  decide (d≤e ∧ (i=131071*b ∨ 132120*b≤ i) ∧ max i (132120*b)≤j ∧
    e*(j+178324-131071)+j+131071*(a-b)≤m*178324) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132120*b)) 1049 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1049 &&
    shoreMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.shoreSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.shoreCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1049) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    have hv := Nat.mul_le_mul_left e (show L+178324-(131071+h)≤j+178324-131071 by omega)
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



end Aster71.Bevel
end
end UnitShoreMeter

section UnitBrookStream
set_option autoImplicit false

set_option maxHeartbeats 2400000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace Aster71.Swell
open Finset Contact Biv Clipped Koala73.Geometry.Halyard71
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

end Aster71.Swell
end
end UnitBrookStream

section UnitVale6x2
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x2k0 : List Node := [⟨1165,8953000⟩,⟨1729,9426532⟩,⟨2483,10144879⟩,⟨4458,12146148⟩,⟨7093,14880191⟩,⟨7688,14964823⟩,⟨8482,15281298⟩,⟨9275,15740393⟩,⟨10334,16489512⟩,⟨10971,16989921⟩,⟨11822,17698843⟩,⟨12672,18441231⟩,⟨13806,19470270⟩,⟨15790,21342337⟩,⟨16924,22440296⟩,⟨18437,23926995⟩,⟨20669,26152685⟩,⟨23646,29161350⟩,⟨26622,32198527⟩,⟨30592,36279199⟩,⟨33568,39352736⟩,⟨37538,43466039⟩,⟨41507,47589035⟩,⟨46800,53098983⟩]
theorem card_Vale6x2k0 : Card 2 6 104000 46800 177840 116 1941366729347625705879 := by
  have hp : pageMix 2 6 104000 46800 177840 116 639 8703106 ns_Vale6x2k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x2k0_0 : Coverage 2 6 104000 46800 46800 46800 6 6 177840 116 1941366729347625705879 1394240 1426593 0 6 :=
  agree (xs:=[⟨77407,116,1426592,2796103357997868756,0⟩]) (by decide +kernel)

theorem edge_Vale6x2k0 : Coverage 2 6 104000 46800 46800 46800 6 6 177840 116 1941366729347625705879 1394240 1426593 0 6 :=
  pass_Vale6x2k0_0
end Aster71.Bevel
end UnitVale6x2

section UnitVale6x3
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x3k0 : List Node := [⟨946,7085816⟩,⟨1386,7447866⟩,⟨1974,8002255⟩,⟨3515,9557159⟩,⟨5571,11687356⟩,⟨6217,11809419⟩,⟨6586,11964181⟩,⟨7080,12233941⟩,⟨7942,12818846⟩,⟨9092,13735372⟩,⟨9784,14332903⟩,⟨10708,15165828⟩,⟨11632,16027321⟩,⟨12864,17206815⟩,⟨15020,19325787⟩,⟨17895,22214928⟩,⟨20319,24683229⟩,⟨23553,28003472⟩,⟨26787,31343222⟩,⟨31099,35814995⟩,⟨34332,39177043⟩,⟨38644,43669418⟩,⟨42955,48167396⟩,⟨48705,54173888⟩]
theorem card_Vale6x3k0 : Card 3 6 104000 48705 258136 104 2095520616201916637253 := by
  have hp : pageMix 3 6 104000 48705 258136 104 536 6898677 ns_Vale6x3k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x3k0_0 : Coverage 3 6 104000 48705 48705 48705 6 6 258136 104 2095520616201916637253 1576360 1604917 0 6 :=
  agree (xs:=[⟨77413,104,1604916,3192907120876446396,0⟩]) (by decide +kernel)

theorem edge_Vale6x3k0 : Coverage 3 6 104000 48705 48705 48705 6 6 258136 104 2095520616201916637253 1576360 1604917 0 6 :=
  pass_Vale6x3k0_0
end Aster71.Bevel
end UnitVale6x3

section UnitVale6x4
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x4k0 : List Node := [⟨1540,7503471⟩,⟨2385,7913882⟩,⟨3229,8407257⟩,⟨4356,9138752⟩,⟨4764,9167134⟩,⟨5310,9302261⟩,⟨5855,9519521⟩,⟨6582,9901934⟩,⟨7127,10240223⟩,⟨7854,10742661⟩,⟨8581,11289841⟩,⟨9552,12072549⟩,⟨10824,13162763⟩,⟨12522,14696287⟩,⟨14219,16288617⟩,⟨16482,18472732⟩,⟨18868,20825214⟩,⟨22050,24013466⟩,⟨25232,27239644⟩,⟨29475,31579224⟩,⟨33717,35945874⟩,⟨39375,41798101⟩,⟨44678,47302265⟩,⟨46800,49524790⟩]
theorem card_Vale6x4k0 : Card 4 6 104000 46800 748800 2017 1788962533946890867625 := by
  have hp : pageMix 4 6 104000 46800 748800 2017 907 7345702 ns_Vale6x4k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x4k0_0 : Coverage 4 6 104000 46800 46800 46800 6 6 748800 2017 1788962533946890867625 1678480 1783241 0 6 :=
  agree (xs:=[⟨96005,2017,1681752,3059165576435277776,0⟩,⟨96042,2017,1685026,3062035243933831816,0⟩,⟨96079,2017,1688300,3064906007919904464,0⟩,⟨96116,2017,1691574,3067777866951439056,0⟩,⟨96153,2017,1694847,3070650819583796776,0⟩,⟨96190,2017,1698121,3073524864369767027,0⟩,⟨96228,2017,1701395,3076477721348131578,0⟩,⟨96265,2017,1704669,3079353975508422806,0⟩,⟨96302,2017,1707942,3082231317425866581,0⟩,⟨96339,2017,1711216,3085109745642869559,0⟩,⟨96413,2017,1717764,3090869855132310591,0⟩,⟨96487,2017,1724311,3096634292264480651,0⟩,⟨96561,2017,1730859,3102430386530948692,0⟩,⟨96645,2018,1737406,3108281753872040701,0⟩,⟨96709,2017,1743954,3114137594416394286,0⟩,⟨96783,2017,1750501,3119997896433382483,0⟩,⟨96857,2017,1757049,3125862648147398464,0⟩,⟨96931,2017,1763596,3131731837737855537,0⟩,⟨97005,2017,1770144,3137605453339187146,0⟩,⟨97080,2017,1776692,3143562946047796588,0⟩,⟨97154,2017,1783240,3149445437300622463,0⟩]) (by decide +kernel)

theorem edge_Vale6x4k0 : Coverage 4 6 104000 46800 46800 46800 6 6 748800 2017 1788962533946890867625 1678480 1783241 0 6 :=
  pass_Vale6x4k0_0
end Aster71.Bevel
end UnitVale6x4

section UnitVale6x5
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x5k0 : List Node := [⟨1632,7950883⟩,⟨2527,8385509⟩,⟨3422,8908634⟩,⟨4616,9683557⟩,⟨5059,9715053⟩,⟨5651,9864695⟩,⟨6242,10104341⟩,⟨7032,10525855⟩,⟨7623,10897178⟩,⟨8413,11448902⟩,⟨9202,12048099⟩,⟨10255,12903333⟩,⟨11635,14093385⟩,⟨13477,15764989⟩,⟨15318,17498959⟩,⟨17774,19876329⟩,⟨20363,22434776⟩,⟨23815,25899582⟩,⟨27267,29404158⟩,⟨31871,34117721⟩,⟨37625,40048685⟩,⟨40913,43451098⟩,⟨45298,47999253⟩,⟨50669,53628481⟩]
theorem card_Vale6x5k0 : Card 5 6 104000 50669 723191 2050 2327150721888593921331 := by
  have hp : pageMix 5 6 104000 50669 723191 2050 961 7783685 ns_Vale6x5k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x5k0_0 : Coverage 5 6 104000 50669 50669 50669 6 6 723191 2050 2327150721888593921331 1780600 1961565 0 6 :=
  agree (xs:=[⟨97494,2050,1783426,3691566650498612563,0⟩,⟨97526,2050,1786254,3694517006536096743,0⟩,⟨97591,2050,1791909,3700512746362899126,0⟩,⟨97656,2050,1797564,3706512270356147951,0⟩,⟨97721,2050,1803219,3712515569532513213,0⟩,⟨97787,2050,1808874,3718615080643067551,0⟩,⟨97852,2050,1814529,3724625960869030174,0⟩,⟨97982,2050,1825840,3736658956078089666,0⟩,⟨98112,2050,1837150,3748706870294719914,0⟩,⟨98242,2050,1848460,3760769630372964106,0⟩,⟨98372,2050,1859770,3772847162774151679,0⟩,⟨98524,2052,1871081,3785125542301308961,0⟩,⟨98827,2056,1893701,3809653892189020719,0⟩,⟨99132,2060,1916322,3834435894035812176,0⟩,⟨99283,2050,1938943,3859277989865711688,0⟩,⟨99543,2050,1961564,3884084038108488333,0⟩]) (by decide +kernel)

theorem edge_Vale6x5k0 : Coverage 5 6 104000 50669 50669 50669 6 6 723191 2050 2327150721888593921331 1780600 1961565 0 6 :=
  pass_Vale6x5k0_0
end Aster71.Bevel
end UnitVale6x5

section UnitVale6x6
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x6k0 : List Node := [⟨1620,7898508⟩,⟨2510,8330473⟩,⟨3399,8849965⟩,⟨4586,9620224⟩,⟨4989,9645730⟩,⟨5528,9771946⟩,⟨6066,9976676⟩,⟨6785,10340494⟩,⟨8042,11146534⟩,⟨8760,11673912⟩,⟨9718,12430288⟩,⟨10974,13488589⟩,⟨12650,14981942⟩,⟨14326,16537924⟩,⟨16561,18677128⟩,⟨18917,20985085⟩,⟨22060,24118708⟩,⟨25202,27292281⟩,⟨29392,31565269⟩,⟨34629,36947750⟩,⟨37621,40036792⟩,⟨41612,44168357⟩,⟨43008,45619560⟩,⟨46500,49282182⟩]
theorem card_Vale6x6k0 : Card 6 6 104000 46500 774409 1917 1920364894968363329092 := by
  have hp : pageMix 6 6 104000 46500 774409 1917 954 7732980 ns_Vale6x6k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x6k0_0 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1920364894968363329092 1782720 1950142 0 6 :=
  agree (xs:=[⟨96150,1917,1785509,3110532022972006529,0⟩,⟨96180,1917,1788299,3112899132963391088,0⟩,⟨96210,1917,1791089,3115267001921952609,0⟩,⟨96240,1917,1793880,3117652713910071904,0⟩,⟨96311,1918,1799461,3122454173765993767,0⟩,⟨96381,1919,1805042,3127196776261563457,0⟩,⟨96452,1920,1810622,3132021517923526157,0⟩,⟨96512,1920,1816203,3136794455820303096,0⟩,⟨96582,1921,1821784,3141527406145228662,0⟩,⟨96653,1922,1827365,3146355871976425582,0⟩,⟨96784,1923,1838526,3155985385662139812,0⟩,⟨96926,1925,1849688,3165643215620867935,0⟩,⟨97057,1926,1860849,3175305768696837862,0⟩,⟨97199,1928,1872011,3184984324314531537,0⟩,⟨97330,1929,1883172,3194675064379340312,0⟩,⟨97473,1931,1894334,3204458853038915941,0⟩,⟨97605,1932,1905495,3214254939780897754,0⟩,⟨97748,1934,1916657,3224063278834790516,0⟩,⟨97681,1917,1927818,3233802612707698111,0⟩,⟨97801,1917,1938980,3243553906686394806,0⟩,⟨97921,1917,1950141,3253317115266916601,0⟩]) (by decide +kernel)

private theorem pass_Vale6x6k0_1 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1920364894968363329092 1950142 2139889 0 6 :=
  agree (xs:=[⟨98041,1917,1961303,3263092192660179496,0⟩,⟨98161,1917,1972464,3272879092791979491,0⟩,⟨98281,1917,1983626,3282677769302992586,0⟩,⟨98401,1917,1994787,3292488175548774781,0⟩,⟨98521,1917,2005949,3302310264599762076,0⟩,⟨98641,1917,2017110,3312143989241270471,0⟩,⟨98761,1917,2028272,3321989301973495966,0⟩,⟨98881,1917,2039433,3331846155011514561,0⟩,⟨99001,1917,2050595,3341714500285282256,0⟩,⟨99121,1917,2061756,3351594289439635051,0⟩,⟨99241,1917,2072918,3361485473834288946,0⟩,⟨99361,1917,2084079,3371388004543839941,0⟩,⟨99482,1917,2095241,3381384494914063718,0⟩,⟨99602,1917,2106402,3391309663858037283,0⟩,⟨99722,1917,2117564,3401246030213938348,0⟩,⟨99842,1917,2128726,3411193543913506913,0⟩,⟨99962,1917,2139888,3421152154603362978,0⟩]) (by decide +kernel)

theorem edge_Vale6x6k0 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1920364894968363329092 1782720 2139889 0 6 :=
  (Coverage.join pass_Vale6x6k0_0 pass_Vale6x6k0_1)
end Aster71.Bevel
end UnitVale6x6

section UnitVale6x7
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x7k0 : List Node := [⟨1516,7387085⟩,⟨2348,7791046⟩,⟨3179,8276696⟩,⟨4289,8997022⟩,⟨4954,9077934⟩,⟨5842,9407799⟩,⟨6730,9898447⟩,⟨7914,10708660⟩,⟨8627,11254576⟩,⟨9579,12031038⟩,⟨10530,12847337⟩,⟨11799,13982674⟩,⟨12750,14859354⟩,⟨14019,16054999⟩,⟨15287,17272387⟩,⟨16979,18923294⟩,⟨19475,21398282⟩,⟨22805,24749365⟩,⟨26135,28136819⟩,⟨30575,32689372⟩,⟨35015,37268631⟩,⟨40935,43400790⟩,⟨43155,45713404⟩,⟨48705,51534785⟩]
theorem card_Vale6x7k0 : Card 7 6 104000 48705 884504 1902 2237668284628377019094 := by
  have hp : pageMix 7 6 104000 48705 884504 1902 893 7231864 ns_Vale6x7k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x7k0_0 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2237668284628377019094 1834840 2046315 0 6 :=
  agree (xs:=[⟨97408,1982,1838615,3465601120825704856,0⟩,⟨97450,1982,1842391,3469260973196948530,0⟩,⟨97503,1983,1846167,3472977139767006909,0⟩,⟨97545,1983,1849944,3476653465787750058,0⟩,⟨97597,1984,1853720,3480272801960505903,0⟩,⟨97639,1984,1857496,3483964364109714665,0⟩,⟨97734,1985,1865049,3491369819366982621,0⟩,⟨97840,1987,1872601,3498801024000141948,0⟩,⟨97935,1988,1880154,3506206288894337830,0⟩,⟨98030,1989,1887707,3513625108394646285,0⟩,⟨98125,1990,1895260,3521056461299285305,0⟩,⟨98220,1991,1902812,3528494250067780691,0⟩,⟨98316,1992,1910365,3536027119301410138,0⟩,⟨98411,1993,1917918,3543477809256746430,0⟩,⟨97489,1902,1925471,3550490835790407861,0⟩,⟨97672,1904,1940576,3564800645056305430,0⟩,⟨97856,1906,1955682,3579229818457187649,0⟩,⟨98052,1909,1970787,3593757792796446637,0⟩,⟨98236,1911,1985892,3608226994267745715,0⟩,⟨98606,1915,2016103,3637452203134679289,0⟩,⟨98990,1920,2046314,3666977077369284588,0⟩]) (by decide +kernel)

private theorem pass_Vale6x7k0_1 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2237668284628377019094 2046315 2318213 0 6 :=
  agree (xs:=[⟨99375,1925,2076525,3696699438979698422,0⟩,⟨99749,1929,2106735,3726582575902469376,0⟩,⟨99746,1902,2136946,3756110167193232423,0⟩,⟨100068,1902,2167157,3785819251050504584,0⟩,⟨100390,1902,2197368,3815616981346349894,0⟩,⟨100713,1902,2227579,3845595290324098579,0⟩,⟨101035,1902,2257790,3875567521439492369,0⟩,⟨101358,1902,2288001,3905718786097194121,0⟩,⟨101680,1902,2318212,3935861327133834677,0⟩]) (by decide +kernel)

theorem edge_Vale6x7k0 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2237668284628377019094 1834840 2318213 0 6 :=
  (Coverage.join pass_Vale6x7k0_0 pass_Vale6x7k0_1)
end Aster71.Bevel
end UnitVale6x7

section UnitVale6x8
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x8k0 : List Node := [⟨1639,7988126⟩,⟨2538,8424427⟩,⟨3437,8949667⟩,⟨4637,9728242⟩,⟨5092,9761696⟩,⟨5699,9917865⟩,⟨6306,10167648⟩,⟨7116,10605156⟩,⟨8533,11561272⟩,⟨9343,12181115⟩,⟨10423,13063931⟩,⟨11839,14291441⟩,⟨13729,16013698⟩,⟨15619,17799605⟩,⟨18139,20245123⟩,⟨20796,22875923⟩,⟨24339,26437415⟩,⟨27882,30038513⟩,⟨32606,34879170⟩,⟨35305,37658657⟩,⟨38904,41376188⟩,⟨42953,45570148⟩,⟨43628,46277522⟩,⟨51896,54949607⟩]
theorem card_Vale6x8k0 : Card 8 6 104000 51896 850415 1931 2813804098775561473852 := by
  have hp : pageMix 8 6 104000 51896 850415 1931 965 7820490 ns_Vale6x8k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x8k0_0 : Coverage 8 6 104000 51896 51896 51896 6 6 850415 1931 2813804098775561473852 1946960 2496537 0 6 :=
  agree (xs:=[⟨98604,1977,1951252,4068435012415705762,0⟩,⟨98651,1977,1955546,4073166646504929502,0⟩,⟨98769,1979,1964133,4082838126523164586,0⟩,⟨98876,1980,1972720,4092518804302171318,0⟩,⟨98994,1982,1981307,4102208655015981058,0⟩,⟨99219,1985,1998481,4121615775466377562,0⟩,⟨99445,1988,2015656,4141160650556770912,0⟩,⟨99660,1990,2032830,4160788249494921015,0⟩,⟨99887,1993,2050004,4180509950069563186,0⟩,⟨100343,1999,2084353,4220269017107870002,0⟩,⟨100801,2005,2118701,4260380663543762911,0⟩,⟨100275,1931,2153050,4298129316675534000,0⟩,⟨100647,1931,2187398,4337051263662010162,0⟩,⟨101019,1931,2221747,4376103896012703392,0⟩,⟨101842,1937,2290444,4455380381286307240,0⟩,⟨102507,1931,2359141,4535581951373890675,0⟩,⟨103252,1931,2427838,4616501896348070693,0⟩,⟨103996,1931,2496536,4697800895613757226,0⟩]) (by decide +kernel)

theorem edge_Vale6x8k0 : Coverage 8 6 104000 51896 51896 51896 6 6 850415 1931 2813804098775561473852 1946960 2496537 0 6 :=
  pass_Vale6x8k0_0
end Aster71.Bevel
end UnitVale6x8

section UnitVale6x9
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x9k0 : List Node := [⟨1662,8100266⟩,⟨2574,8542772⟩,⟨3486,9075517⟩,⟨4702,9864343⟩,⟨5100,9888615⟩,⟨5631,10008636⟩,⟨6162,10204830⟩,⟨6871,10554854⟩,⟨8111,11334716⟩,⟨8819,11846643⟩,⟨9765,12583654⟩,⟨11004,13616265⟩,⟨12658,15077273⟩,⟨14311,16601408⟩,⟨16516,18700548⟩,⟨18840,20967628⟩,⟨21940,24048416⟩,⟨25039,27170803⟩,⟨29173,31378684⟩,⟨31387,33646247⟩,⟨34339,36680720⟩,⟨37291,39725066⟩,⟨41228,43796913⟩,⟨46051,48854715⟩]
theorem card_Vale6x9k0 : Card 9 6 104000 46051 842754 1856 2087753152765778490931 := by
  have hp : pageMix 9 6 104000 46051 842754 1856 979 7930343 ns_Vale6x9k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x9k0_0 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2087753152765778490931 1979080 2166111 0 6 :=
  agree (xs:=[⟨97588,1856,1984000,3219223710863283246,0⟩,⟨97639,1856,1988922,3223337666676380354,0⟩,⟨97691,1856,1993844,3227534630574088754,0⟩,⟨97742,1856,1998766,3231653178266008773,0⟩,⟨97793,1856,2003688,3235773995734677729,0⟩,⟨97844,1856,2008610,3239897080406467246,0⟩,⟨97947,1856,2018454,3248230997180774706,0⟩,⟨98049,1856,2028297,3256493084067731169,0⟩,⟨98152,1856,2038141,3264845321491812208,0⟩,⟨98254,1856,2047985,3273125508971717061,0⟩,⟨98357,1856,2057829,3281495981623308341,0⟩,⟨98459,1856,2067672,3289794184663869234,0⟩,⟨98562,1856,2077516,3298182806233349543,0⟩,⟨98664,1856,2087360,3306498938923531376,0⟩,⟨98767,1856,2097204,3314905622213921626,0⟩,⟨98869,1856,2107047,3323239597763946549,0⟩,⟨98972,1856,2116891,3331664254690909778,0⟩,⟨99177,1856,2136579,3348458527024098561,0⟩,⟨99279,1856,2146422,3356841061753140856,0⟩,⟨99382,1856,2156266,3365401499598098520,0⟩,⟨99484,1856,2166110,3373887753820164526,0⟩]) (by decide +kernel)

private theorem pass_Vale6x9k0_1 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2087753152765778490931 2166111 2291619 0 6 :=
  agree (xs:=[⟨99587,1856,2175954,3382466198135832394,0⟩,⟨99689,1856,2185797,3390970237565076104,0⟩,⟨99792,1856,2195641,3399566594303966493,0⟩,⟨99894,1856,2205485,3408088325311687448,0⟩,⟨99997,1856,2215329,3416702499428030212,0⟩,⟨100099,1856,2225172,3425241827396942346,0⟩,⟨100202,1856,2235016,3433873722846694635,0⟩,⟨100305,1856,2244860,3442514485620558209,0⟩,⟨100356,1856,2249782,3446796196286785821,0⟩,⟨100407,1856,2254704,3451080071911762699,0⟩,⟨100458,1856,2259625,3455366109487115915,0⟩,⟨100510,1856,2264547,3459738409842070941,0⟩,⟨100561,1856,2269469,3464028804505088353,0⟩,⟨100612,1856,2274391,3468321351988179133,0⟩,⟨100638,1856,2276852,3470510537067496205,0⟩,⟨100663,1856,2279313,3472616049252372651,0⟩,⟨100689,1856,2281774,3474806329126523729,0⟩,⟨100715,1856,2284235,3476997166532755351,0⟩,⟨100740,1856,2286696,3479104266363990669,0⟩,⟨100766,1856,2289157,3481296196214176893,0⟩,⟨100791,1856,2291618,3483404345721824635,0⟩]) (by decide +kernel)

private theorem pass_Vale6x9k0_2 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2087753152765778490931 2291619 2294080 0 6 :=
  agree (xs:=[⟨100804,1856,2292848,3484500786620781301,0⟩,⟨100817,1856,2294079,3485597366454020417,0⟩]) (by decide +kernel)

theorem edge_Vale6x9k0 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 2087753152765778490931 1979080 2294080 0 6 :=
  (Coverage.join pass_Vale6x9k0_0 (Coverage.join pass_Vale6x9k0_1 pass_Vale6x9k0_2))
private def ns_Vale6x9k1 : List Node := [⟨1730,8428404⟩,⟨2679,8889011⟩,⟨3627,9442852⟩,⟨4893,10264177⟩,⟨5345,10294641⟩,⟨5949,10442344⟩,⟨6553,10680658⟩,⟨7359,11101061⟩,⟨7962,11472667⟩,⟨8768,12026257⟩,⟨9573,12628954⟩,⟨10648,13491620⟩,⟨12057,14694840⟩,⟨13936,16386931⟩,⟨15815,18146026⟩,⟨18322,20561367⟩,⟨20964,23162721⟩,⟨24488,26689993⟩,⟨28011,30259090⟩,⟨32710,35062169⟩,⟨36233,38684740⟩,⟨40932,43536178⟩,⟨42498,45174533⟩,⟨51896,55031394⟩]
theorem card_Vale6x9k1 : Card 9 6 104000 51896 842754 1855 2950197797816112737966 := by
  have hp : pageMix 9 6 104000 51896 842754 1855 1019 8251307 ns_Vale6x9k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x9k1_0 : Coverage 9 6 104000 51896 51896 51896 6 6 842754 1855 2950197797816112737966 2294080 2674861 0 6 :=
  agree (xs:=[⟨101299,1855,2341676,4513839926219529033,0⟩,⟨101795,1855,2389274,4567728411738699933,0⟩,⟨103013,1871,2484469,4678218885481759674,0⟩,⟨103776,1855,2579664,4788842051701894944,0⟩,⟨104767,1855,2674860,4900788214629852470,0⟩]) (by decide +kernel)

theorem edge_Vale6x9k1 : Coverage 9 6 104000 51896 51896 51896 6 6 842754 1855 2950197797816112737966 2294080 2674861 0 6 :=
  pass_Vale6x9k1_0
end Aster71.Bevel
end UnitVale6x9

section UnitVale6x10
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Aster71.Bevel
open Swell
private def ns_Vale6x10k0 : List Node := [⟨1746,8508238⟩,⟨2704,8973049⟩,⟨3661,9532015⟩,⟨4939,10360976⟩,⟨5353,10385691⟩,⟨5907,10510011⟩,⟨6460,10713130⟩,⟨7199,11076133⟩,⟨8490,11884776⟩,⟨9228,12416613⟩,⟨10213,13181819⟩,⟨11504,14255226⟩,⟨13227,15774324⟩,⟨14949,17359715⟩,⟨17246,19543873⟩,⟨19667,21903418⟩,⟨22897,25111143⟩,⟨26126,28362758⟩,⟨30432,32743903⟩,⟨34737,37157829⟩,⟨37197,39690711⟩,⟨40479,43078993⟩,⟨42632,45315906⟩,⟨48015,50961646⟩]
theorem card_Vale6x10k0 : Card 10 6 104000 48015 814885 1887 2453111913043439802177 := by
  have hp : pageMix 10 6 104000 48015 814885 1887 1028 8329678 ns_Vale6x10k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x10k0_0 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2453111913043439802177 2011200 2251668 0 6 :=
  agree (xs:=[⟨98295,1887,2017527,3537026159488030183,0⟩,⟨98362,1887,2023855,3542922381353647663,0⟩,⟨98441,1888,2030183,3548903659956491598,0⟩,⟨98520,1889,2036511,3554892939817830467,0⟩,⟨98666,1890,2049167,3566828394433855073,0⟩,⟨98823,1892,2061824,3578717629663814782,0⟩,⟨98970,1893,2074480,3590802836977798899,0⟩,⟨99128,1895,2087136,3602815598388938338,0⟩,⟨99287,1897,2099792,3614936499016806624,0⟩,⟨99300,1887,2112449,3626891956848928068,0⟩,⟨99434,1887,2125105,3638955455074274871,0⟩,⟨99568,1887,2137761,3651035766210157414,0⟩,⟨99702,1887,2150417,3663132840038779113,0⟩,⟨99836,1887,2163074,3675246626019925448,0⟩,⟨99970,1887,2175730,3687377073290963963,0⟩,⟨100104,1887,2188386,3699524130666844266,0⟩,⟨100238,1887,2201042,3711687746640098029,0⟩,⟨100372,1887,2213699,3723867869380838988,0⟩,⟨100506,1887,2226355,3736064446736762943,0⟩,⟨100640,1887,2239011,3748277426233147758,0⟩,⟨100774,1887,2251667,3760506755072853361,0⟩]) (by decide +kernel)

private theorem pass_Vale6x10k0_1 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2453111913043439802177 2251668 2416200 0 6 :=
  agree (xs:=[⟨100908,1887,2264324,3772752380136321744,0⟩,⟨101042,1887,2276980,3785014247981576963,0⟩,⟨101176,1887,2289636,3797292304844225138,0⟩,⟨101310,1887,2302292,3809586496637454453,0⟩,⟨101444,1887,2314949,3821896768952035156,0⟩,⟨101578,1887,2327605,3834223067056319559,0⟩,⟨101712,1887,2340261,3846565335896242038,0⟩,⟨101846,1887,2352917,3858923520095319033,0⟩,⟨101913,1887,2359245,3865108563061228207,0⟩,⟨101980,1887,2365574,3871297563954649048,0⟩,⟨102047,1887,2371902,3877490515762841066,0⟩,⟨102114,1887,2378230,3883687411452912651,0⟩,⟨102181,1887,2384558,3889888243971821071,0⟩,⟨102248,1887,2390886,3896093006246372474,0⟩,⟨102315,1887,2397214,3902301691183221886,0⟩,⟨102382,1887,2403542,3908514291668873213,0⟩,⟨102416,1887,2406706,3911668449982448278,0⟩,⟨102449,1887,2409870,3914730800569679239,0⟩,⟨102483,1887,2413034,3917886939523114222,0⟩,⟨102516,1887,2416199,3920951210731841628,0⟩]) (by decide +kernel)

theorem edge_Vale6x10k0 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2453111913043439802177 2011200 2416200 0 6 :=
  (Coverage.join pass_Vale6x10k0_0 pass_Vale6x10k0_1)
private def ns_Vale6x10k1 : List Node := [⟨1792,8732751⟩,⟨2775,9209691⟩,⟨3758,9783873⟩,⟨5069,10634278⟩,⟨5520,10663582⟩,⟨6122,10805832⟩,⟨6723,11036245⟩,⟨7526,11445101⟩,⟨8127,11807954⟩,⟨8930,12349809⟩,⟨9732,12941227⟩,⟨10802,13788893⟩,⟨12206,14975237⟩,⟨14078,16647007⟩,⟨15950,18388072⟩,⟨18448,20782404⟩,⟨21080,23363612⟩,⟨24591,26867155⟩,⟨28101,30414780⟩,⟨30107,32456419⟩,⟨32782,35190926⟩,⟨37462,39999703⟩,⟨40973,43625037⟩,⟨51896,55080934⟩]
theorem card_Vale6x10k1 : Card 10 6 104000 51896 812822 1839 3079893040912871251752 := by
  have hp : pageMix 10 6 104000 51896 812822 1839 1056 8549505 ns_Vale6x10k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x10k1_0 : Coverage 10 6 104000 51896 51896 51896 6 6 812822 1839 3079893040912871251752 2416200 2853185 0 6 :=
  agree (xs:=[⟨102756,1863,2470822,4663938308605468079,0⟩,⟨102980,1839,2525445,4726698756289547399,0⟩,⟨104108,1839,2634691,4854016797341148931,0⟩,⟨105235,1839,2743937,4982385958108010018,0⟩,⟨106362,1839,2853184,5111943387040815539,0⟩]) (by decide +kernel)

theorem edge_Vale6x10k1 : Coverage 10 6 104000 51896 51896 51896 6 6 812822 1839 3079893040912871251752 2416200 2853185 0 6 :=
  pass_Vale6x10k1_0
end Aster71.Bevel
end UnitVale6x10

section UnitGrove6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 80000
namespace Aster71.Spire.Third.Cliff
open Aster71.Bevel
theorem leg6x4r1p3q6m4h0g6x0 : Row ⟨1000000,10,28000512,20417822464000⟩ 4 6 6 345000 136206 36333 63635 1 3 3508650 5518 76906012404788558392638 true 524284 1153859 := by
  apply onRow (ss := [⟨⟨524284,1031604,0,296162,5844,216798261148720134982,10,251424428442514496,6071243211547733126,107422069178738⟩,26855517294684⟩,⟨⟨1031605,1152893,0,292909,5843,210806176027496002937,10,246914353058027594,2763487212979318647,105495121853234⟩,26373780463308⟩,⟨⟨1152894,1153791,0,292945,5844,210888043270901186181,10,246724258640011734,2737694238205616565,105413903270581⟩,26353475817645⟩,⟨⟨1153792,1153856,0,292947,5844,210891294625124311517,10,246730256521276837,2736047774143165948,105416465888781⟩,26354116472195⟩,⟨⟨1153857,1153857,0,292947,5844,210891294625124311517,10,246730256521276837,2736021420026693753,105416465888781⟩,26354116472195⟩,⟨⟨1153858,1153858,0,292947,5844,210891294625124311517,10,246730256521276837,2735995065910221558,105416465888781⟩,26354116472195⟩])
  decide +kernel
theorem leg6x4r1p3q6m4h0g6 : Row ⟨1000000,10,28000512,20417822464000⟩ 4 6 6 345000 136206 36333 63635 1 3 3508650 5518 76906012404788558392638 true 524284 1153859 := leg6x4r1p3q6m4h0g6x0
theorem grove6x4r1p3q6m4h0 : Grove ⟨1000000,10,28000512,20417822464000⟩ 4 6 345000 136206 36333 63635 1 3 3508650 5518 76906012404788558392638 524284 1153859 := Row.all leg6x4r1p3q6m4h0g6
theorem leg6x4r1p3q6m4h1g6x0 : Row ⟨1000000,14,24000512,32412418464000⟩ 4 6 6 345000 134878 36680 58429 1 3 3508650 4878 75431922566682293673538 true 1153859 1678480 := by
  apply onRow (ss := [⟨⟨1153859,1547324,0,298520,5025,233050381096877989986,14,223161164095061939,6775980797762161578,81725802563439⟩,20431450640859⟩,⟨⟨1547325,1662084,0,302148,5066,239993685842559108611,14,223023516224382706,4428534275411752124,81675393332299⟩,20418848333074⟩,⟨⟨1662085,1678479,0,302691,5074,241069217702582531391,14,222556031213928542,4085186211990314905,81504191556126⟩,20376047889031⟩])
  decide +kernel
theorem leg6x4r1p3q6m4h1g6 : Row ⟨1000000,14,24000512,32412418464000⟩ 4 6 6 345000 134878 36680 58429 1 3 3508650 4878 75431922566682293673538 true 1153859 1678480 := leg6x4r1p3q6m4h1g6x0
theorem grove6x4r1p3q6m4h1 : Grove ⟨1000000,14,24000512,32412418464000⟩ 4 6 345000 134878 36680 58429 1 3 3508650 4878 75431922566682293673538 1153859 1678480 := Row.all leg6x4r1p3q6m4h1g6
end Aster71.Spire.Third.Cliff
end UnitGrove6x4r1p3q6m4
