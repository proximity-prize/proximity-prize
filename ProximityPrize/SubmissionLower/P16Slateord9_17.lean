import ProximityPrize.SubmissionLower.LabelGuard
import ProximityPrize.SubmissionLower.P16CliffWindow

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
  decide (d≤e ∧ (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132102*b)) 1031 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1031 &&
    rillMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.rillSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.rillCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1031) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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

theorem weighted_windBands {good : ℕ → ℕ → ℕ → Prop} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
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
      increment AB (FrameBounds.residual AB (toE H)) ω (weightedTotalDegree ω (toE H)) t*bdr t ≤ (l+1)*c)
    (hpay : ∀ t ≤ w, Pine71.Swell.Bands (good t) 0 (l+1) (bdr t)) :
    ∃ t ≤ w, ∃ j ≤ l, ∃ r, good t j r ∧ ∃ i ≤ j,
      Banner.Escape (towerSpace φ pin msg (fun i => payAt m e ξ (μ i)) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      r) (view φ AB ω (w+1)) (view φ AB ω (t+1)) i i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ,hQ,hS⟩)
  have h₁ := archive_wind hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter bal hM.whole hM.extra
  have hf₀ : FrameBounds.allows AB (toE H) := by
    unfold FrameBounds.allows
    dsimp only
    rw [base_degree,base_index,DoubleCut.base_top,base_pair,base_slope]
    exact ⟨hM.meter.size,hM.meter.width,hZ.trans hM.meter.cap,hQ.trans hM.meter.joint,hS.trans (hM.meter.sloped.trans hL)⟩
  have hr (t : ℕ) := roof_increment hφ (base_ne hh.prime.ne_zero) hf₀ l t (ω:=ω)
  obtain ⟨t,hw,j,hj,r,hq,i,hi,esc⟩ := sieveCBands (frame:=view φ AB ω) (project_faithful hφ hh) hz₀ hp₀ hs store_le
    (roof_start φ l AB ω) (roof_mono φ l AB ω)
    (fun _ => by infer_instance) (fun t _ => hr t)
    (fun P hP => project_slope (palette_mono le_rfl stock_le (store_le hP)) hL hω) ht hpay h₁
  refine ⟨t,hw,j,hj,r,hq,i,hi,esc.mono ?_⟩
  refine Submodule.span_mono (Set.image_mono ?_)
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
      (δ+(1031-h₀)*Z₀+L*σ) L h₀ := by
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
  edge (x.bound 0+x.lower*σ) c x.lower 0 && edge (x.charge+max x.lower (132102*b)*σ) c (max x.lower (132102*b)) 1031 &&
  edge (x.bound 0+x.upper*σ) c x.upper 0 && edge (x.charge+x.upper*σ) c x.upper 1031 &&
  wingCheck b u a w z p L₀ t r L₁ x.level x.stride (x.charge+x.upper*σ) x.order x.wage x.rebate

theorem Window.wing_sound {x : Window}
    (hx : x.wing T b u g a w z p t r l d c σ=true)
    (hh : h≤1031) (hl : x.lower≤L) (hr : L≤x.upper) (hd : (131071+h)*b≤L) :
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
  have hi' : x.lower≤(131071+0)*b ∨ 132102*b≤x.lower := by omega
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
  ∀ h L g,h≤1031 → (131071+h)*b≤L → i≤L → L<j → g₀≤g → g≤g₁ →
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
  decide (d≤e ∧ (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132102*b)) 1031 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1031 &&
    flexMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.brookSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.brookCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1031) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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


theorem interpolateFlexBands {good : ℕ → ℕ → ℕ → Prop} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H=r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      DoubleCut.incrementBrook t₀ a w z q₀ r₀ H.totalDegree (Raw.index H) (DoubleCut.spanIndex r₀ (toE H)) t*bdr t ≤ (l+1)*c)
    (hpay : ∀ t ≤ w, Pine71.Swell.Bands (good t) 0 (l+1) (bdr t)) :
    ∃ t ≤ w, ∃ j ≤ l, ∃ r, good t j r ∧ ∃ i ≤ j,
      Banner.Escape (towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      r) (DoubleCut.tailViewC φ a w z q₀ r₀ (w+1)) (DoubleCut.tailViewC φ a w z q₀ r₀ (t+1)) i i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ.le,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := DoubleCut.roof_incrementBrook hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((DoubleCut.base_top H).trans hZ) hM.meter.cap ((DoubleCut.base_pair H).trans hQ) hM.meter.joint l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,j,hj,r,hq,i,hi,esc⟩ := sieveCBands (frame:=DoubleCut.tailViewC φ a w z q₀ r₀) (project_faithful hφ hh) (Or.inl hZ) (Or.inl hQ) hs store_le
    (DoubleCut.roof_startC φ l a w z q₀ r₀) (DoubleCut.roof_monoC φ l a w z q₀ r₀)
    (fun _ => by infer_instance) (fun t _ => hr t)
    (fun P hP => DoubleCut.project_capC φ (palette_mono le_rfl (fun _ h => (caps.mp (stock_le h)).1) (store_le hP))) ht hpay h₁
  refine ⟨t,hw,j,hj,r,hq,i,hi,esc.mono ?_⟩
  refine Submodule.span_mono (Set.image_mono ?_)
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
  decide (d≤e ∧ (i=131071*b ∨ 132102*b≤ i) ∧ max i (132102*b)≤j ∧
    e*(j+178305-131071)+j+131071*(a-b)≤m*178305) &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c i 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c (max i (132102*b)) 1031 &&
    cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 0 && cornerB b u a w z q₀ L₀ t₀ r₀ L₁ l m e δ c j 1031 &&
    shoreMeter b u a w z q₀ L₀ t₀ r₀ L₁ m e δ


theorem Ticket.shoreSound (x : Ticket) (hg : g₀≤g) (hg' : g≤g₁)
    (hx : x.shoreCheck b u a w z q₀ t₀ r₀ l d c g₀ g₁ i=true)
    (hh : h≤1031) (hl : i≤L) (hr : L≤x.top) (hd : (131071+h)*b≤L) :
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
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e q t k) 0 (l+1) (f t)

theorem streamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rillCheck a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => oneBand (g:= incrementR r a w z b u q) (good:= fun t j r => Mixed b u a w j e q t r) (bdr u q i x xs) ?_ (fun t ht => bdr_mix ha'.positive (le_min_iff.mp hu).1 ht hc')⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)


theorem streamCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → bandsCheck (rillPlan a w z b u r q) w u q l c bands=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hval⟩ := pageBands_basic h
  refine ⟨ha',fun q hq hu => ?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e q t r)
    (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq) (by omega)
    (fun p ht => hval p ht q (le_min_iff.mp hu).1) (hc q hq hu)

end Pine71.Swell
end
end UnitBrookStream

section UnitVale6x2
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x2k0 : List Node := [⟨1165,8801285⟩,⟨1729,9266661⟩,⟨2483,9972664⟩,⟨4458,11939572⟩,⟨7093,14626692⟩,⟨7094,14627828⟩,⟨7688,14711189⟩,⟨8482,15021782⟩,⟨9275,15472695⟩,⟨10334,16208681⟩,⟨10971,16700380⟩,⟨11822,17397006⟩,⟨12672,18126552⟩,⟨13806,19137826⟩,⟨15790,20977635⟩,⟨16924,22056697⟩,⟨18437,23517823⟩,⟨20669,25705253⟩,⟨23646,28662225⟩,⟨26622,31647237⟩,⟨30592,35657842⟩,⟨33568,38678612⟩,⟨37538,42721306⟩,⟨41507,46773534⟩,⟨46800,52188913⟩]
theorem card_Vale6x2k0 : Card 2 6 104000 46800 177840 116 1908201846654002545307 := by
  have hp : pageMix 2 6 104000 46800 177840 116 639 8555755 ns_Vale6x2k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x2k0_0 : Coverage 2 6 104000 46800 46800 46800 6 6 177840 116 1908201846654002545307 1394240 1426593 0 6 :=
  agree (xs:=[⟨77416,116,1426592,2796764175600370575,0⟩]) (by decide +kernel)

theorem edge_Vale6x2k0 : Coverage 2 6 104000 46800 46800 46800 6 6 177840 116 1908201846654002545307 1394240 1426593 0 6 :=
  pass_Vale6x2k0_0
end Pine71.Bevel
end UnitVale6x2

section UnitVale6x3
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x3k0 : List Node := [⟨946,6965736⟩,⟨1386,7321549⟩,⟨1974,7866408⟩,⟨3515,9394614⟩,⟨5571,11488250⟩,⟨5572,11489464⟩,⟨6217,11609135⟩,⟨6586,11761040⟩,⟨7080,12025966⟩,⟨7942,12600585⟩,⟨9092,13501173⟩,⟨9784,14088361⟩,⟨10708,14906902⟩,⟨11632,15753542⟩,⟨12864,16912725⟩,⟨15020,18995249⟩,⟨17895,21834740⟩,⟨20319,24260644⟩,⟨23553,27523874⟩,⟨26787,30806287⟩,⟨31099,35201300⟩,⟨34332,38505642⟩,⟨38644,42920915⟩,⟨42955,47341699⟩,⟨48705,53245111⟩]
theorem card_Vale6x3k0 : Card 3 6 104000 48705 258136 104 2059682009774713778219 := by
  have hp : pageMix 3 6 104000 48705 258136 104 536 6781870 ns_Vale6x3k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x3k0_0 : Coverage 3 6 104000 48705 48705 48705 6 6 258136 104 2059682009774713778219 1576360 1604917 0 6 :=
  agree (xs:=[⟨77421,104,1604916,3193562456181848482,0⟩]) (by decide +kernel)

theorem edge_Vale6x3k0 : Coverage 3 6 104000 48705 48705 48705 6 6 258136 104 2059682009774713778219 1576360 1604917 0 6 :=
  pass_Vale6x3k0_0
end Pine71.Bevel
end UnitVale6x3

section UnitVale6x4
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x4k0 : List Node := [⟨1540,7428653⟩,⟨2385,7831449⟩,⟨3229,8315557⟩,⟨4356,9033139⟩,⟨4393,9058366⟩,⟨4395,9058366⟩,⟨4764,9080032⟩,⟨5310,9205609⟩,⟨5855,9413257⟩,⟨6582,9782766⟩,⟨7127,10111341⟩,⟨7854,10600789⟩,⟨8581,11134951⟩,⟨9552,11900248⟩,⟨10824,12967625⟩,⟨12522,14470638⟩,⟨14219,16032457⟩,⟨16482,18175871⟩,⟨18868,20485431⟩,⟨22050,23616431⟩,⟨25232,26785350⟩,⟨29475,31048574⟩,⟨33717,35338880⟩,⟨39375,41089276⟩,⟨44678,46497995⟩,⟨46800,48675092⟩]
theorem card_Vale6x4k0 : Card 4 6 104000 46800 748800 2017 1761049278925555706879 := by
  have hp : pageMix 4 6 104000 46800 748800 2017 907 7273820 ns_Vale6x4k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x4k0_0 : Coverage 4 6 104000 46800 46800 46800 6 6 748800 2017 1761049278925555706879 1678480 1783241 0 6 :=
  agree (xs:=[⟨95979,2017,1678582,3057149710074369264,0⟩,⟨95981,2017,1678684,3057304757458353045,0⟩,⟨95983,2017,1678889,3057459808053029468,0⟩,⟨95985,2017,1679094,3057614861858171641,0⟩,⟨95987,2017,1679298,3057769918873552651,0⟩,⟨95990,2017,1679503,3058002510415326202,0⟩,⟨95992,2017,1679707,3058157575455311413,0⟩,⟨95994,2017,1679912,3058312643704741090,0⟩,⟨95997,2017,1680116,3058545252096096739,0⟩,⟨96001,2017,1680525,3058855407848841795,0⟩,⟨96006,2017,1680934,3059243120586938704,0⟩,⟨96011,2017,1681343,3059630853374127492,0⟩,⟨96015,2017,1681752,3059941054036840728,0⟩,⟨96020,2017,1682162,3060328822903452604,0⟩,⟨96024,2017,1682571,3060639052425101337,0⟩,⟨96029,2017,1682980,3061026857359627567,0⟩,⟨96034,2017,1683389,3061414682326912365,0⟩,⟨96043,2017,1684208,3062112817739227608,0⟩,⟨96052,2017,1685026,3062811018025431128,0⟩,⟨96062,2017,1685845,3063586872182642371,0⟩,⟨96071,2017,1686663,3064285209356704367,0⟩,⟨96084,2017,1687482,3065294033019167412,0⟩,⟨96089,2017,1688300,3065682078112048512,0⟩,⟨96099,2017,1689119,3066458228264416929,0⟩,⟨96108,2017,1689937,3067156831743973263,0⟩,⟨96126,2017,1691574,3068554232853939739,0⟩,⟨96145,2017,1693211,3070029548044637421,0⟩,⟨96163,2017,1694847,3071427480805769513,0⟩,⟨96182,2017,1696484,3072903356812043426,0⟩,⟨96200,2017,1698121,3074301820519630759,0⟩,⟨96219,2017,1699758,3075778256596955694,0⟩,⟨96238,2017,1701395,3077254979988579901,0⟩,⟨96269,2017,1703032,3079664987084254497,0⟩,⟨96275,2017,1704669,3080131528280879983,0⟩,⟨96306,2017,1706306,3082542446509805479,0⟩,⟨96312,2017,1707942,3083009163936643293,0⟩,⟨96349,2017,1711216,3085887885497580007,0⟩,⟨96386,2017,1714490,3088767691502828569,0⟩,⟨96423,2017,1717764,3091648580488945203,0⟩,⟨96460,2017,1721038,3094530550989914419,0⟩,⟨96497,2017,1724311,3097413601537138489,0⟩,⟨96534,2017,1727585,3100297730659447990,0⟩,⟨96571,2017,1730859,3103220850022608477,0⟩,⟨96618,2018,1734133,3106147241263736527,0⟩,⟨96655,2018,1737406,3109072822534494286,0⟩,⟨96682,2017,1740680,3112000486380678381,0⟩,⟨96719,2017,1743954,3114929266667050291,0⟩,⟨96756,2017,1747228,3117859161925116229,0⟩,⟨96793,2017,1750501,3120790170683571168,0⟩,⟨96830,2017,1753775,3123722291468298838,0⟩,⟨96867,2017,1757049,3126655522802371729,0⟩,⟨96904,2017,1760323,3129589863206051088,0⟩,⟨96942,2017,1763596,3132604662986963146,0⟩,⟨96979,2017,1766870,3135541246953393321,0⟩,⟨97016,2017,1770144,3138478935493086364,0⟩,⟨97053,2017,1773418,3141417727114982578,0⟩,⟨97090,2017,1776692,3144357620325211023,0⟩,⟨97127,2017,1779966,3147298613627089519,0⟩,⟨97164,2017,1783240,3150240705521124643,0⟩]) (by decide +kernel)

theorem edge_Vale6x4k0 : Coverage 4 6 104000 46800 46800 46800 6 6 748800 2017 1761049278925555706879 1678480 1783241 0 6 :=
  pass_Vale6x4k0_0
end Pine71.Bevel
end UnitVale6x4

section UnitVale6x5
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x5k0 : List Node := [⟨1632,7871594⟩,⟨2527,8298155⟩,⟨3422,8811455⟩,⟨4616,9571640⟩,⟨4655,9598610⟩,⟨4657,9598610⟩,⟨5059,9622557⟩,⟨5651,9761843⟩,⟨6242,9991064⟩,⟨7032,10398553⟩,⟨7623,10759341⟩,⟨8413,11296945⟩,⟨9202,11882013⟩,⟨10255,12718362⟩,⟨11635,13883636⟩,⟨13477,15522139⟩,⟨15318,17223008⟩,⟨17774,19556205⟩,⟨20363,22068076⟩,⟨23815,25470772⟩,⟨27267,28913229⟩,⟨31871,33543938⟩,⟨37625,39371347⟩,⟨40913,42714583⟩,⟨45298,47183816⟩,⟨50669,52708377⟩]
theorem card_Vale6x5k0 : Card 5 6 104000 50669 723191 2050 2290633190591095333971 := by
  have hp : pageMix 5 6 104000 50669 723191 2050 961 7707505 ns_Vale6x5k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x5k0_0 : Coverage 5 6 104000 50669 50669 50669 6 6 723191 2050 2290633190591095333971 1780600 1961565 0 6 :=
  agree (xs:=[⟨97488,2050,1782013,3691013561175294220,0⟩,⟨97504,2050,1783426,3692488537939875086,0⟩,⟨97531,2050,1784840,3694978082738862271,0⟩,⟨97537,2050,1786254,3695531403803240348,0⟩,⟨97569,2050,1789082,3698482994941411024,0⟩,⟨97602,2050,1791909,3701527784657880346,0⟩,⟨97634,2050,1794737,3704481239144344518,0⟩,⟨97667,2050,1797564,3707527948160433856,0⟩,⟨97732,2050,1803219,3713531885323423119,0⟩,⟨97797,2050,1808874,3719539587134819808,0⟩,⟨97862,2050,1814529,3725551044558056961,0⟩,⟨97987,2050,1820185,3737122061991848376,0⟩,⟨97992,2050,1825840,3737585189971043809,0⟩,⟨98122,2050,1837150,3749634248778931851,0⟩,⟨98252,2050,1848460,3761698147805555524,0⟩,⟨98382,2050,1859770,3773776813482035516,0⟩,⟨98534,2052,1871081,3786067869047801436,0⟩,⟨98707,2056,1882391,3798444130878140986,0⟩,⟨98838,2056,1893701,3810697123290121176,0⟩,⟨99143,2060,1916322,3835481670267550563,0⟩,⟨99293,2050,1938943,3860230981273585958,0⟩,⟨99553,2050,1961564,3885039287117189253,0⟩]) (by decide +kernel)

theorem edge_Vale6x5k0 : Coverage 5 6 104000 50669 50669 50669 6 6 723191 2050 2290633190591095333971 1780600 1961565 0 6 :=
  pass_Vale6x5k0_0
end Pine71.Bevel
end UnitVale6x5

section UnitVale6x6
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x6k0 : List Node := [⟨1620,7819734⟩,⟨2510,8243685⟩,⟨3399,8753421⟩,⟨4586,9509031⟩,⟨4624,9534688⟩,⟨4626,9534688⟩,⟨4989,9554468⟩,⟨5528,9671268⟩,⟨6066,9866522⟩,⟨6785,10217595⟩,⟨8042,11001220⟩,⟨8760,11515750⟩,⟨9718,12254956⟩,⟨10974,13290716⟩,⟨12650,14753960⟩,⟨14326,16279814⟩,⟨16561,18378825⟩,⟨18917,20644402⟩,⟨22060,23721478⟩,⟨25202,26838515⟩,⟨29392,31036101⟩,⟨34629,36324333⟩,⟨37621,39359527⟩,⟨41612,43419262⟩,⟨43008,44841719⟩,⟨46500,48436664⟩]
theorem card_Vale6x6k0 : Card 6 6 104000 46500 774409 1917 1890518665354870283412 := by
  have hp : pageMix 6 6 104000 46500 774409 1917 954 7657284 ns_Vale6x6k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x6k0_0 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1890518665354870283412 1782720 1950142 0 6 :=
  agree (xs:=[⟨96132,1917,1782894,3109112121555144576,0⟩,⟨96134,1917,1783068,3109269874870379669,0⟩,⟨96138,1917,1783417,3109585391633663355,0⟩,⟨96141,1917,1783766,3109822038071571527,0⟩,⟨96145,1917,1784114,3110137578474793801,0⟩,⟨96149,1917,1784463,3110453132384410711,0⟩,⟨96155,1917,1784812,3110926488569917806,0⟩,⟨96160,1917,1785509,3111320975265483803,0⟩,⟨96168,1917,1786207,3111952197853911579,0⟩,⟨96175,1917,1786904,3112504561907660116,0⟩,⟨96185,1917,1787602,3113293725101545921,0⟩,⟨96190,1917,1788299,3113688338319076099,0⟩,⟨96205,1917,1789694,3114872304417421831,0⟩,⟨96220,1917,1791089,3116056460120324108,0⟩,⟨96235,1917,1792485,3117252786748021495,0⟩,⟨96250,1917,1793880,3118452633253466706,0⟩,⟨96291,1918,1796671,3120873978275294337,0⟩,⟨96321,1918,1799461,3123253968578598961,0⟩,⟨96361,1919,1802252,3125615572955618327,0⟩,⟨96391,1919,1805042,3127987503756256422,0⟩,⟨96432,1920,1807832,3130439291821079057,0⟩,⟨96462,1920,1810622,3132812756590966451,0⟩,⟨96522,1920,1816203,3137596439953798698,0⟩,⟨96592,1921,1821784,3142329897841015140,0⟩,⟨96663,1922,1827365,3147148621983216967,0⟩,⟨96734,1923,1832946,3151986199147227749,0⟩,⟨96794,1923,1838526,3156789420531149865,0⟩,⟨96875,1925,1844107,3161591194635702126,0⟩,⟨96936,1925,1849688,3166444500480443140,0⟩,⟨97062,1926,1855269,3175708798010075992,0⟩,⟨97067,1926,1860849,3176111848549770515,0⟩,⟨97209,1928,1872011,3185791421214375990,0⟩,⟨97341,1929,1883172,3195563990328860208,0⟩,⟨97483,1931,1894334,3205267981422298443,0⟩,⟨97615,1932,1905495,3215065082491107056,0⟩,⟨97758,1934,1916657,3224874432075955204,0⟩,⟨97691,1917,1927818,3234614764355386349,0⟩,⟨97811,1917,1938980,3244367052959499594,0⟩,⟨97931,1917,1950141,3254131252360570939,0⟩]) (by decide +kernel)

private theorem pass_Vale6x6k0_1 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1890518665354870283412 1950142 2139889 0 6 :=
  agree (xs:=[⟨98051,1917,1961303,3263907316745756384,0⟩,⟨98171,1917,1972464,3273695200017091929,0⟩,⟨98291,1917,1983626,3283494855791493574,0⟩,⟨98411,1917,1994787,3293306237400757319,0⟩,⟨98531,1917,2005949,3303129297891559164,0⟩,⟨98651,1917,2017110,3312963990025455109,0⟩,⟨98772,1917,2028272,3322892367116117026,0⟩,⟨98892,1917,2039433,3332750275614648091,0⟩,⟨99012,1917,2050595,3342619671928241656,0⟩,⟨99132,1917,2061756,3352500507675597721,0⟩,⟨99252,1917,2072918,3362392734190296286,0⟩,⟨99372,1917,2084079,3372296302520797351,0⟩,⟨99492,1917,2095241,3382211163430440916,0⟩,⟨99612,1917,2106402,3392137267397446981,0⟩,⟨99732,1917,2117564,3402074564614915546,0⟩,⟨99852,1917,2128726,3412023004990826611,0⟩,⟨99967,1917,2134307,3421567336788670196,0⟩,⟨99972,1917,2139888,3421982538148040176,0⟩]) (by decide +kernel)

theorem edge_Vale6x6k0 : Coverage 6 6 104000 46500 46500 46500 6 6 774409 1917 1890518665354870283412 1782720 2139889 0 6 :=
  (Coverage.join pass_Vale6x6k0_0 pass_Vale6x6k0_1)
end Pine71.Bevel
end UnitVale6x6

section UnitVale6x7
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x7k0 : List Node := [⟨1516,7313411⟩,⟨2348,7709877⟩,⟨3179,8186406⟩,⟨4289,8893033⟩,⟨4325,8918150⟩,⟨4327,8918150⟩,⟨4954,8987563⟩,⟨5842,9301794⟩,⟨6730,9776666⟩,⟨7914,10565731⟩,⟨8627,11098877⟩,⟨9579,11858264⟩,⟨10530,12657490⟩,⟨11799,13770028⟩,⟨12750,14629614⟩,⟨14019,15802443⟩,⟨15287,16997027⟩,⟨16979,18617499⟩,⟨19475,21047582⟩,⟨22805,24338749⟩,⟨26135,27666279⟩,⟨30575,32138928⟩,⟨35015,36638279⟩,⟨40935,42663890⟩,⟨43155,44929109⟩,⟨48705,50650600⟩]
theorem card_Vale6x7k0 : Card 7 6 104000 48705 884504 1902 2202266463387876035371 := by
  have hp : pageMix 7 6 104000 48705 884504 1902 893 7161076 ns_Vale6x7k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x7k0_0 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2202266463387876035371 1834840 2046315 0 6 :=
  agree (xs:=[⟨97368,1981,1835075,3463017658483246570,0⟩,⟨97381,1982,1835311,3463259520149159719,0⟩,⟨97376,1981,1835783,3463720896607941974,0⟩,⟨97392,1982,1836255,3464213425797516022,0⟩,⟨97397,1982,1836727,3464647055556106833,0⟩,⟨97402,1982,1837199,3465080707986604745,0⟩,⟨97408,1982,1837671,3465601120825704856,0⟩,⟨97418,1982,1838615,3466468548082898139,0⟩,⟨97429,1982,1839559,3467422822748222389,0⟩,⟨97439,1982,1840503,3468293392861037485,0⟩,⟨97455,1982,1841447,3469700819533013637,0⟩,⟨97460,1982,1842391,3470140689047419980,0⟩,⟨97481,1982,1844279,3471988394043609651,0⟩,⟨97513,1983,1846167,3473845336620683062,0⟩,⟨97534,1983,1848056,3475685029521865114,0⟩,⟨97555,1983,1849944,3477533959531550448,0⟩,⟨97602,1984,1851832,3480707268487203830,0⟩,⟨97607,1984,1853720,3481144950550298593,0⟩,⟨97650,1984,1857496,3484933755851559072,0⟩,⟨97702,1985,1861273,3488547926591297061,0⟩,⟨97744,1985,1865049,3492251854274661125,0⟩,⟨97808,1987,1868825,3496014837793859984,0⟩,⟨97850,1987,1872601,3499671895585974355,0⟩,⟨97903,1988,1876378,3503417664855819362,0⟩,⟨97945,1988,1880154,3507083784886745445,0⟩,⟨98040,1989,1887707,3514509455273158934,0⟩,⟨98135,1990,1895260,3521941575165093469,0⟩,⟨98231,1991,1902812,3529468721977798332,0⟩,⟨98326,1992,1910365,3536913770668414848,0⟩,⟨98421,1993,1917918,3544365222025091280,0⟩,⟨97499,1902,1925471,3551378962932838070,0⟩,⟨97602,1904,1933024,3558576118798132480,0⟩,⟨97683,1904,1940576,3565779185661731911,0⟩,⟨97866,1906,1955682,3580133821779803506,0⟩,⟨98062,1909,1970787,3594650277951189793,0⟩,⟨98247,1911,1985892,3609210315119819772,0⟩,⟨98454,1915,2000998,3623793880717312405,0⟩,⟨98617,1915,2016103,3638453043433406707,0⟩,⟨99000,1920,2046314,3667889834967480731,0⟩]) (by decide +kernel)

private theorem pass_Vale6x7k0_1 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2202266463387876035371 2046315 2318213 0 6 :=
  agree (xs:=[⟨99385,1925,2076525,3697602884371238428,0⟩,⟨99760,1929,2106735,3727592940035226621,0⟩,⟨99756,1902,2136946,3757031465886714581,0⟩,⟨100078,1902,2167157,3786743317862436841,0⟩,⟨100401,1902,2197368,3816636469992349882,0⟩,⟨100723,1902,2227579,3846524807378969362,0⟩,⟨101046,1902,2257790,3876592934767179448,0⟩,⟨101368,1902,2288001,3906653624135255884,0⟩,⟨101691,1902,2318212,3936892520928191735,0⟩]) (by decide +kernel)

theorem edge_Vale6x7k0 : Coverage 7 6 104000 48705 48705 48705 6 6 884504 1902 2202266463387876035371 1834840 2318213 0 6 :=
  (Coverage.join pass_Vale6x7k0_0 pass_Vale6x7k0_1)
end Pine71.Bevel
end UnitVale6x7

section UnitVale6x8
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def ns_Vale6x8k0 : List Node := [⟨1639,7908447⟩,⟨2538,8336654⟩,⟨3437,8852031⟩,⟨4637,9615799⟩,⟨4676,9641912⟩,⟨4679,9641912⟩,⟨5092,9668582⟩,⟨5699,9814136⟩,⟨6306,10053211⟩,⟨7116,10476339⟩,⟨8533,11407156⟩,⟨9343,12012492⟩,⟨10423,12875939⟩,⟨11839,14078023⟩,⟨13729,15766315⟩,⟨15619,17518239⟩,⟨18139,19918432⟩,⟨20796,22501432⟩,⟨24339,25999175⟩,⟨27882,29536517⟩,⟨32606,34292159⟩,⟨35305,37023072⟩,⟨38904,40675830⟩,⟨42953,44796917⟩,⟨43628,45484901⟩,⟨51896,54006843⟩]
theorem card_Vale6x8k0 : Card 8 6 104000 51896 850415 1931 2769253808138057042326 := by
  have hp : pageMix 8 6 104000 51896 850415 1931 965 7743927 ns_Vale6x8k0=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x8k0_0 : Coverage 8 6 104000 51896 51896 51896 6 6 850415 1931 2769253808138057042326 1946960 2496537 0 6 :=
  agree (xs:=[⟨98590,1977,1949106,4067026017225133638,0⟩,⟨98614,1977,1951252,4069441557798103965,0⟩,⟨98662,1977,1955546,4074283625173016247,0⟩,⟨98732,1979,1959840,4079109486238255713,0⟩,⟨98780,1979,1964133,4083946904744264667,0⟩,⟨98886,1980,1972720,4093536049681929968,0⟩,⟨99004,1982,1981307,4103218540984343575,0⟩,⟨99230,1985,1998481,4122728745845595627,0⟩,⟨99456,1988,2015656,4142275710554150278,0⟩,⟨99671,1990,2032830,4161923069843123536,0⟩,⟨99898,1993,2050004,4181646857424698244,0⟩,⟨100348,1999,2067179,4220787669191484755,0⟩,⟨100354,1999,2084353,4221410083997268868,0⟩,⟨100812,2005,2118701,4261525862068962165,0⟩,⟨100285,1931,2153050,4299173882274562365,0⟩,⟨100657,1931,2187398,4338099363610905767,0⟩,⟨101029,1931,2221747,4377155486419521037,0⟩,⟨101852,1937,2290444,4456456425321944102,0⟩,⟨102518,1931,2359141,4536773118015074605,0⟩,⟨103262,1931,2427838,4617591426324209939,0⟩,⟨104007,1931,2496536,4699006480063138545,0⟩]) (by decide +kernel)

theorem edge_Vale6x8k0 : Coverage 8 6 104000 51896 51896 51896 6 6 850415 1931 2769253808138057042326 1946960 2496537 0 6 :=
  pass_Vale6x8k0_0
end Pine71.Bevel
end UnitVale6x8

section UnitVale6x9
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def bands_Vale6x9k0 : List Pine71.Swell.LabelChain := [⟨105344,979,3022555,[⟨1662,3443778⟩,⟨1674,3451788⟩,⟨2574,3766275⟩,⟨3486,4411443⟩,⟨4702,5451666⟩,⟨4742,5487764⟩,⟨4744,5489572⟩,⟨5100,5814478⟩,⟨5631,6309090⟩,⟨6162,6812886⟩,⟨6871,7496160⟩,⟨8111,8711329⟩,⟨8819,9413171⟩,⟨9765,10357329⟩,⟨11004,11602050⟩,⟨12658,13273688⟩,⟨14311,14952100⟩,⟨16516,17199061⟩,⟨18840,19573983⟩,⟨21940,22748881⟩,⟨25039,25928006⟩,⟨29173,30174169⟩,⟨31387,32449972⟩,⟨34339,35485746⟩,⟨37291,38522746⟩,⟨41228,42574560⟩,⟨46051,47545091⟩]⟩,⟨210688,979,4068170,[⟨1662,4435656⟩,⟨2369,4884878⟩,⟨2574,4895990⟩,⟨3486,5239242⟩,⟨4702,6061174⟩,⟨4742,6092027⟩,⟨4744,6093574⟩,⟨5100,6375519⟩,⟨5631,6816320⟩,⟨6162,7275732⟩,⟨6871,7910604⟩,⟨8111,9061727⟩,⟨8819,9735173⟩,⟨9765,10647884⟩,⟨11004,11859669⟩,⟨12658,13497462⟩,⟨14311,15149912⟩,⟨16516,17370371⟩,⟨18840,19724101⟩,⟨21940,22877741⟩,⟨25039,26040890⟩,⟨29173,30271034⟩,⟨31387,32539996⟩,⟨34339,35568023⟩,⟨37291,38598504⟩,⟨41228,42643077⟩,⟨46051,47611808⟩]⟩,⟨316032,979,4891439,[⟨1662,5219333⟩,⟨2574,5767647⟩,⟨2902,5983924⟩,⟨3486,6073272⟩,⟨4702,6674795⟩,⟨4742,6700343⟩,⟨4744,6701627⟩,⟨5100,6940126⟩,⟨5631,7326507⟩,⟨6162,7741046⟩,⟨6871,8327005⟩,⟨8111,9413473⟩,⟨8819,10058285⟩,⟨9765,10939311⟩,⟨11004,12117941⟩,⟨12658,13721698⟩,⟨14311,15348066⟩,⟨16516,17541920⟩,⟨18840,19874393⟩,⟨21940,23006721⟩,⟨25039,26153860⟩,⟨29173,30367958⟩,⟨31387,32630069⟩,⟨34339,35650340⟩,⟨37291,38674294⟩,⟨41228,42711621⟩,⟨46051,47678735⟩]⟩,⟨421377,979,5598148,[⟨1662,5891081⟩,⟨2574,6410513⟩,⟨3351,6909762⟩,⟨3486,6911302⟩,⟨4702,7291514⟩,⟨4742,7311725⟩,⟨4744,7312745⟩,⟨5100,7507517⟩,⟨5631,7839094⟩,⟨6162,8208423⟩,⟨6871,8745097⟩,⟨8111,9766431⟩,⟨8819,10382411⟩,⟨9765,11231547⟩,⟨11004,12376829⟩,⟨12658,13946379⟩,⟨14311,15546552⟩,⟨16516,17713705⟩,⟨18840,20024855⟩,⟨21940,23135818⟩,⟨25039,26266915⟩,⟨29173,30464942⟩,⟨31387,32720193⟩,⟨34339,35732697⟩,⟨37291,38750118⟩,⟨41228,42780191⟩,⟨46051,47745873⟩]⟩,⟨526721,979,6229987,[⟨1662,6490082⟩,⟨2574,6985170⟩,⟨3486,7553625⟩,⟨3747,7726314⟩,⟨4702,7910605⟩,⟨4742,7925462⟩,⟨4744,7926217⟩,⟨5100,8077106⟩,⟨5631,8353640⟩,⟨6162,8677531⟩,⟨6871,9164648⟩,⟨8111,10120473⟩,⟨8819,10707457⟩,⟨9765,11524527⟩,⟨11004,12636292⟩,⟨12658,14171479⟩,⟨14311,15745352⟩,⟨16516,17885714⟩,⟨18840,20175481⟩,⟨21940,23265029⟩,⟨25039,26380053⟩,⟨29173,30561983⟩,⟨31387,32810365⟩,⟨34339,35815093⟩,⟨37291,38825974⟩,⟨41228,42848786⟩,⟨46051,47813221⟩]⟩,⟨632065,979,6808521,[⟨1662,7036921⟩,⟨2574,7510271⟩,⟨3486,8061497⟩,⟨4105,8464510⟩,⟨4702,8531561⟩,⟨4742,8541056⟩,⟨4744,8541545⟩,⟨5100,8648467⟩,⟨5631,8869812⟩,⟨6162,9148112⟩,⟨6871,9585475⟩,⟨8111,10475495⟩,⟨8819,11033346⟩,⟨9765,11818202⟩,⟨11004,12896300⟩,⟨12658,14396982⟩,⟨14311,15944460⟩,⟨16516,18057943⟩,⟨18840,20326269⟩,⟨21940,23394354⟩,⟨25039,26493274⟩,⟨29173,30659082⟩,⟨31387,32900585⟩,⟨34339,35897529⟩,⟨37291,38901862⟩,⟨41228,42917407⟩,⟨46051,47880782⟩]⟩,⟨737409,979,7346616,[⟨1662,7543992⟩,⟨2574,7997256⟩,⟨3486,8533473⟩,⟨4435,9144970⟩,⟨4702,9154004⟩,⟨4742,9158134⟩,⟨4744,9158357⟩,⟨5100,9221274⟩,⟨5631,9387346⟩,⟨6162,9619954⟩,⟨6871,10007420⟩,⟨8111,10831404⟩,⟨8819,11360009⟩,⟨9765,12112523⟩,⟨11004,13156821⟩,⟨12658,14622870⟩,⟨14311,16143863⟩,⟨16516,18230388⟩,⟨18840,20477216⟩,⟨21940,23523790⟩,⟨25039,26606577⟩,⟨29173,30756238⟩,⟨31387,32990854⟩,⟨34339,35980003⟩,⟨37291,38977783⟩,⟨41228,42986053⟩,⟨46051,47948555⟩]⟩,⟨842754,979,7852685,[⟨1662,8019451⟩,⟨2574,8453749⟩,⟨3486,8976491⟩,⟨4702,9750316⟩,⟨4742,9778004⟩,⟨4744,9778004⟩,⟨5100,9795279⟩,⟨5631,9906034⟩,⟨6162,10092885⟩,⟨6871,10430353⟩,⟨8111,11188120⟩,⟨8819,11687385⟩,⟨9765,12407448⟩,⟨11004,13417829⟩,⟨12658,14849129⟩,⟨14311,16343553⟩,⟨16516,18403043⟩,⟨18840,20628321⟩,⟨21940,23653337⟩,⟨25039,26719962⟩,⟨29173,30853452⟩,⟨31387,33081171⟩,⟨34339,36062517⟩,⟨37291,39053736⟩,⟨41228,43054725⟩,⟨46051,48016543⟩]⟩]
theorem card_Vale6x9k0 : Card 9 6 104000 46051 842754 1856 1958258900105785223597 := by
  have hp : pageMixBands 9 6 104000 46051 842754 1856 bands_Vale6x9k0=true := by decide +kernel
  refine plainCardBands hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x9k0_0 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 1958258900105785223597 1979080 2166111 0 6 :=
  agree (xs:=[⟨97573,1856,1981540,3218014157180870709,0⟩,⟨97598,1856,1984000,3220030189442354781,0⟩,⟨97644,1856,1986461,3223741118169457946,0⟩,⟨97649,1856,1988922,3224144591526277569,0⟩,⟨97701,1856,1993844,3228342009928946229,0⟩,⟨97752,1856,1998766,3232461002877652808,0⟩,⟨97803,1856,2003688,3236582265099008514,0⟩,⟨97855,1856,2008610,3240786670167174986,0⟩,⟨97906,1856,2013532,3244912507570777151,0⟩,⟨97957,1856,2018454,3249040606451045941,0⟩,⟨98060,1856,2028297,3257384632437713578,0⟩,⟨98162,1856,2038141,3265656707189694143,0⟩,⟨98265,1856,2047985,3274019006849472801,0⟩,⟨98367,1856,2057829,3282309135431633226,0⟩,⟨98470,1856,2067672,3290689622853130593,0⟩,⟨98572,1856,2077516,3298997719748798378,0⟩,⟨98675,1856,2087360,3307396308133264266,0⟩,⟨98777,1856,2097204,3315722286947024161,0⟩,⟨98880,1856,2107047,3324138888608350508,0⟩,⟨98982,1856,2116891,3332482662066044513,0⟩,⟨99085,1856,2126735,3340917188430765381,0⟩,⟨99187,1856,2136579,3349278668379492746,0⟩,⟨99290,1856,2146422,3357754850497586841,0⟩,⟨99392,1856,2156266,3366233092890069943,0⟩,⟨99495,1856,2166110,3374803467825971161,0⟩]) (by decide +kernel)

private theorem pass_Vale6x9k0_1 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 1958258900105785223597 2166111 2291619 0 6 :=
  agree (xs:=[⟨99597,1856,2175954,3383299537122984362,0⟩,⟨99700,1856,2185797,3391887866812261819,0⟩,⟨99802,1856,2195641,3400401669828762585,0⟩,⟨99905,1856,2205485,3409007859673653659,0⟩,⟨100007,1856,2215329,3417539302236013849,0⟩,⟨100110,1856,2225172,3426163256640483191,0⟩,⟨100207,1856,2230094,3434292972770104524,0⟩,⟨100212,1856,2235016,3434712243586489083,0⟩,⟨100264,1856,2239938,3439073897923259476,0⟩,⟨100315,1856,2244860,3443353865956218801,0⟩,⟨100366,1856,2249782,3447636001360909143,0⟩,⟨100418,1856,2254704,3452004328628127720,0⟩,⟨100469,1856,2259625,3456290832111356489,0⟩,⟨100520,1856,2264547,3460579493877470644,0⟩,⟨100566,1856,2267008,3464449547358469268,0⟩,⟨100571,1856,2269469,3464870310901228945,0⟩,⟨100612,1856,2271930,3468321351988179133,0⟩,⟨100623,1856,2274391,3469247477510927776,0⟩,⟨100648,1856,2276852,3471352680017215588,0⟩,⟨100674,1856,2279313,3473542638054243848,0⟩,⟨100699,1856,2281774,3475648892940129921,0⟩,⟨100720,1856,2283005,3477418545302901769,0⟩,⟨100725,1856,2284235,3477839944673980649,0⟩,⟨100738,1856,2285466,3478935679430468880,0⟩,⟨100751,1856,2286696,3480031553379087280,0⟩,⟨100766,1856,2287927,3481296196214176893,0⟩,⟨100776,1856,2289157,3482139394314309396,0⟩,⟨100783,1856,2289773,3482729681939059476,0⟩,⟨100791,1856,2290388,3483404345721824635,0⟩,⟨100796,1856,2291003,3483826037314716946,0⟩,⟨100802,1856,2291618,3484332094361223960,0⟩]) (by decide +kernel)

private theorem pass_Vale6x9k0_2 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 1958258900105785223597 2291619 2294080 0 6 :=
  agree (xs:=[⟨100809,1856,2292233,3484922531655955244,0⟩,⟨100815,1856,2292848,3485428652823269176,0⟩,⟨100818,1856,2293156,3485681724502101170,0⟩,⟨100822,1856,2293464,3486019164911910900,0⟩,⟨100824,1856,2293772,3486187890046984926,0⟩,⟨100828,1856,2294079,3486525350176544278,0⟩]) (by decide +kernel)

theorem edge_Vale6x9k0 : Coverage 9 6 104000 46051 46051 46051 6 6 842754 1856 1958258900105785223597 1979080 2294080 0 6 :=
  (Coverage.join pass_Vale6x9k0_0 (Coverage.join pass_Vale6x9k0_1 pass_Vale6x9k0_2))
private def ns_Vale6x9k1 : List Node := [⟨1730,8344319⟩,⟨2679,8796382⟩,⟨3627,9339823⟩,⟨4893,10145528⟩,⟨4934,10173908⟩,⟨4936,10173908⟩,⟨5345,10196862⟩,⟨5949,10334013⟩,⟨6553,10561685⟩,⟨7359,10967794⟩,⟨7962,11328659⟩,⟨8768,11867853⟩,⟨9573,12456141⟩,⟨10648,13299535⟩,⟨12057,14477463⟩,⟨13936,16135793⟩,⟨15815,17861107⟩,⟨18322,20231361⟩,⟨20964,22785187⟩,⟨24488,26249055⟩,⟨28011,29754758⟩,⟨32710,34473275⟩,⟨36233,38032443⟩,⟨40932,42799311⟩,⟨42498,44399522⟩,⟨51896,54087246⟩]
theorem card_Vale6x9k1 : Card 9 6 104000 51896 842754 1855 2903696966941328583702 := by
  have hp : pageMix 9 6 104000 51896 842754 1855 1019 8170512 ns_Vale6x9k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x9k1_0 : Coverage 9 6 104000 51896 51896 51896 6 6 842754 1855 2903696966941328583702 2294080 2674861 0 6 :=
  agree (xs:=[⟨101310,1855,2341676,4515032504349449410,0⟩,⟨101805,1855,2389274,4568830529630809035,0⟩,⟨103023,1871,2484469,4679335216054673837,0⟩,⟨103787,1855,2579664,4790079895726825804,0⟩,⟨104778,1855,2674860,4902035595357461837,0⟩]) (by decide +kernel)

theorem edge_Vale6x9k1 : Coverage 9 6 104000 51896 51896 51896 6 6 842754 1855 2903696966941328583702 2294080 2674861 0 6 :=
  pass_Vale6x9k1_0
end Pine71.Bevel
end UnitVale6x9

section UnitVale6x10
set_option autoImplicit false
set_option maxHeartbeats 42000000
set_option maxRecDepth 32000
namespace Pine71.Bevel
open Swell
private def bands_Vale6x10k0 : List Pine71.Swell.LabelChain := [⟨407442,1028,5879672,[⟨1746,6187580⟩,⟨2704,6733212⟩,⟨3519,7256178⟩,⟨3661,7258767⟩,⟨4939,7658384⟩,⟨4980,7679100⟩,⟨4983,7680630⟩,⟨5353,7882956⟩,⟨5907,8228461⟩,⟨6460,8612510⟩,⟨7199,9171006⟩,⟨8490,10232753⟩,⟨9228,10873971⟩,⟨10213,11757053⟩,⟨11504,12949169⟩,⟨13227,14582805⟩,⟨14949,16248620⟩,⟨17246,18504939⟩,⟨19667,20911494⟩,⟨22897,24151807⟩,⟨26126,27413387⟩,⟨30432,31785183⟩,⟨34737,36172774⟩,⟨37197,38685265⟩,⟨40479,42041800⟩,⟨42632,44245974⟩,⟨48015,49793489⟩]⟩,⟨814885,1028,8248100,[⟨1746,8423343⟩,⟨2704,8879533⟩,⟨3661,9428004⟩,⟨4939,10241201⟩,⟨4980,10268760⟩,⟨4983,10268760⟩,⟨5353,10287712⟩,⟨5907,10402367⟩,⟨6460,10595759⟩,⟨7199,10945678⟩,⟨8490,11731321⟩,⟨9228,12249961⟩,⟨10213,12997522⟩,⟨11504,14047768⟩,⟨13227,15535920⟩,⟨14949,17090361⟩,⟨17246,19233215⟩,⟨19667,21549214⟩,⟨22897,24698828⟩,⟨26126,27892343⟩,⟨30432,32196002⟩,⟨34737,36532454⟩,⟨37197,39021063⟩,⟨40479,42350277⟩,⟨42632,44538822⟩,⟨48015,50087333⟩]⟩]
theorem card_Vale6x10k0 : Card 10 6 104000 48015 814885 1887 2352181652119202143409 := by
  have hp : pageMixBands 10 6 104000 48015 814885 1887 bands_Vale6x10k0=true := by decide +kernel
  refine plainCardBands hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x10k0_0 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2352181652119202143409 2011200 2251668 0 6 :=
  agree (xs:=[⟨98272,1887,2014363,3535004309332258598,0⟩,⟨98306,1887,2017527,3537993308876164891,0⟩,⟨98373,1887,2023855,3543902246681722927,0⟩,⟨98451,1888,2030183,3549784161929450105,0⟩,⟨98530,1889,2036511,3555774085224534849,0⟩,⟨98609,1890,2042839,3561768380436940548,0⟩,⟨98676,1890,2049167,3567721736544400758,0⟩,⟨98834,1892,2061824,3579701702977786361,0⟩,⟨98980,1893,2074480,3591698724958262744,0⟩,⟨99138,1895,2087136,3603712753856061963,0⟩,⟨99297,1897,2099792,3615833587827500191,0⟩,⟨99311,1887,2112449,3627881609379183626,0⟩,⟨99445,1887,2125105,3639946489653039391,0⟩,⟨99579,1887,2137761,3652028178727221694,0⟩,⟨99713,1887,2150417,3664126626357466807,0⟩,⟨99847,1887,2163074,3676241781977093066,0⟩,⟨99981,1887,2175730,3688373594697000871,0⟩,⟨100115,1887,2188386,3700522013305672686,0⟩,⟨100249,1887,2201042,3712686986269173039,0⟩,⟨100383,1887,2213699,3724868461731148522,0⟩,⟨100517,1887,2226355,3737066387512827791,0⟩,⟨100651,1887,2239011,3749280711113021566,0⟩,⟨100785,1887,2251667,3761511379708122631,0⟩]) (by decide +kernel)

private theorem pass_Vale6x10k0_1 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2352181652119202143409 2251668 2416200 0 6 :=
  agree (xs:=[⟨100919,1887,2264324,3773758340152105834,0⟩,⟨101053,1887,2276980,3786021538976528087,0⟩,⟨101187,1887,2289636,3798300922390528366,0⟩,⟨101321,1887,2302292,3810596436280827711,0⟩,⟨101455,1887,2314949,3822908026211729226,0⟩,⟨101589,1887,2327605,3835235637425118079,0⟩,⟨101717,1887,2333933,3847026176668321791,0⟩,⟨101723,1887,2340261,3847579214840461502,0⟩,⟨101790,1887,2346589,3853756973573038533,0⟩,⟨101857,1887,2352917,3859938703054808791,0⟩,⟨101924,1887,2359245,3866124396310025636,0⟩,⟨101991,1887,2365574,3872314046342791306,0⟩,⟨102058,1887,2371902,3878507646137056919,0⟩,⟨102125,1887,2378230,3884705188656622471,0⟩,⟨102192,1887,2384558,3890906666845136838,0⟩,⟨102225,1887,2387722,3893962570705892071,0⟩,⟨102259,1887,2390886,3897112073626097774,0⟩,⟨102292,1887,2394050,3900169909857992588,0⟩,⟨102326,1887,2397214,3903321401902851913,0⟩,⟨102359,1887,2400378,3906381167003112874,0⟩,⟨102393,1887,2403542,3909534644558594767,0⟩,⟨102421,1887,2405124,3912132381626757311,0⟩,⟨102426,1887,2406706,3912596335014523263,0⟩,⟨102443,1887,2408288,3914173939133935742,0⟩,⟨102460,1887,2409870,3915751794456370728,0⟩,⟨102477,1887,2411452,3917329900864793191,0⟩,⟨102493,1887,2413034,3918815406745342967,0⟩,⟨102510,1887,2414617,3920394000221566653,0⟩,⟨102521,1887,2415408,3921415576679480911,0⟩,⟨102527,1887,2416199,3921972844439073066,0⟩]) (by decide +kernel)

theorem edge_Vale6x10k0 : Coverage 10 6 104000 48015 48015 48015 6 6 814885 1887 2352181652119202143409 2011200 2416200 0 6 :=
  (Coverage.join pass_Vale6x10k0_0 pass_Vale6x10k0_1)
private def ns_Vale6x10k1 : List Node := [⟨1792,8645621⟩,⟨2775,9113715⟩,⟨3758,9677116⟩,⟨5069,10511349⟩,⟨5112,10540944⟩,⟨5114,10540944⟩,⟨5520,10562575⟩,⟨6122,10694315⟩,⟨6723,10914146⟩,⟨7526,11308772⟩,⟨8127,11660926⟩,⟨8930,12188447⟩,⟨9732,12765515⟩,⟨10802,13594005⟩,⟨12206,14755152⟩,⟨14078,16393293⟩,⟨15950,18100706⟩,⟨18448,20450116⟩,⟨21080,22983978⟩,⟨24591,26424353⟩,⟨28101,29908818⟩,⟨30107,31914360⟩,⟨32782,34600727⟩,⟨37462,39325280⟩,⟨40973,42884827⟩,⟨51896,54135949⟩]
theorem card_Vale6x10k1 : Card 10 6 104000 51896 812822 1839 3031516604609171598223 := by
  have hp : pageMix 10 6 104000 51896 812822 1839 1056 8465779 ns_Vale6x10k1=true := by decide +kernel
  refine plainCard hp (by decide) (by decide) (by decide) (by decide) ?_
  intro q hq ht
  change 3≤q at hq
  interval_cases q <;> decide +kernel

private theorem pass_Vale6x10k1_0 : Coverage 10 6 104000 51896 51896 51896 6 6 812822 1839 3031516604609171598223 2416200 2853185 0 6 :=
  agree (xs:=[⟨102766,1863,2470822,4665056381223271205,0⟩,⟨102991,1839,2525445,4727934558467370655,0⟩,⟨103555,1839,2580068,4791450870814781717,0⟩,⟨104119,1839,2634691,4855264186653550156,0⟩,⟨105246,1839,2743937,4983644480467793346,0⟩,⟨106373,1839,2853184,5113233279149034441,0⟩]) (by decide +kernel)

theorem edge_Vale6x10k1 : Coverage 10 6 104000 51896 51896 51896 6 6 812822 1839 3031516604609171598223 2416200 2853185 0 6 :=
  pass_Vale6x10k1_0
end Pine71.Bevel
end UnitVale6x10

section UnitGrove6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 240000000
set_option maxRecDepth 80000
namespace Pine71.Spire.Third.Cliff
open Pine71.Bevel
theorem leg6x4r1p3q6m4h0g6x0 : Row ⟨1000000,10,28000512,20417807611712⟩ 4 6 6 345000 135206 36333 63635 1 3 3508650 5518 74323983822928457658902 true 524284 1151859 := by
  apply onRow (ss := [⟨⟨524284,1031604,0,296162,5844,215080824559559311935,10,239947742162880578,5792252285974159352,102518610134959⟩,25629652533739⟩,⟨⟨1031605,1151858,0,292905,5843,209686683726375095118,10,231381104274701147,2613424792691228735,98858480633805⟩,24714620158451⟩])
  decide +kernel
theorem leg6x4r1p3q6m4h0g6 : Row ⟨1000000,10,28000512,20417807611712⟩ 4 6 6 345000 135206 36333 63635 1 3 3508650 5518 74323983822928457658902 true 524284 1151859 := leg6x4r1p3q6m4h0g6x0
theorem grove6x4r1p3q6m4h0 : Grove ⟨1000000,10,28000512,20417807611712⟩ 4 6 345000 135206 36333 63635 1 3 3508650 5518 74323983822928457658902 524284 1151859 := Row.all leg6x4r1p3q6m4h0g6
theorem leg6x4r1p3q6m4h1g6x0 : Row ⟨1000000,14,24000512,32412403464000⟩ 4 6 6 345000 134878 36680 58429 1 3 3508650 4878 74118788296711163551247 true 1151859 1678480 := by
  apply onRow (ss := [⟨⟨1151859,1547324,0,298552,5025,233113629649693208950,14,223200733282976052,6775698164617737230,81740293541975⟩,20435073385493⟩,⟨⟨1547325,1662084,0,302180,5066,240057901728725237986,14,223065227273124705,4427879327604889436,81690668700430⟩,20422667175107⟩,⟨⟨1662085,1678479,0,302723,5074,241124949777314437357,14,222652823986225388,4085482463577202874,81539638884206⟩,20384909721051⟩])
  decide +kernel
theorem leg6x4r1p3q6m4h1g6 : Row ⟨1000000,14,24000512,32412403464000⟩ 4 6 6 345000 134878 36680 58429 1 3 3508650 4878 74118788296711163551247 true 1151859 1678480 := leg6x4r1p3q6m4h1g6x0
theorem grove6x4r1p3q6m4h1 : Grove ⟨1000000,14,24000512,32412403464000⟩ 4 6 345000 134878 36680 58429 1 3 3508650 4878 74118788296711163551247 1151859 1678480 := Row.all leg6x4r1p3q6m4h1g6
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
  decide (1031*(m+n*x)*(y*z)+t*(x*r)<c*(x*r)*(y*z))

theorem cut_sound (hi : 0 < i) (hj : 0<j) (hk : 0<k) (hr : 0<r)
    (h : cutTest c m n t i j k r=true) : Cut c m n t i j k ((r:ℚ)/1031) := by
  simp only [cutTest,decide_eq_true_eq] at h
  have he : 1031*((m:ℚ)+n*i)*(j*k)+(t:ℚ)*(i*r)<(c:ℚ)*(i*r)*(j*k) := by exact_mod_cast h
  have h₁ : (0:ℚ) < i := by exact_mod_cast hi
  have h₂ : (0:ℚ)<j := by exact_mod_cast hj
  have h₃ : (0:ℚ)<k := by exact_mod_cast hk
  have h₄ : (0:ℚ)<r := by exact_mod_cast hr
  unfold Cut
  field_simp
  linarith only [he]

structure Offer (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0≤k
  above : 1031*k<y
  cap : y≤1031*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1031*timberBoth b u a w l*47234) (k+1) (y-1031*k) y (y/1031)
  bend : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1031*timberBoth b u a w l*hazard u) (k+1) (y-1031*k) e (y/1031)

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
  have hY : blend θ (y/1031) (y'/1031)=blend θ y y'/1031 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1031*x) (y'-1031*x') = blend θ y y'-1031*blend θ x x' := by unfold blend;ring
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
  decide (1031*k<y ∧ y≤1031*l) &&
    cutTest (fuel b u) m n (1031*m*47234) (k+1) (y-1031*k) y y &&
    cutTest (fuel b u) m n (1031*m*hazard u) (k+1) (y-1031*k) e y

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
    (hc : Cut c m n (1031*m*47234) (k+1:ℚ) (y-1031*k) y (y/1031))
    (hd : Cut c m n (1031*m*t) (k+1:ℚ) (y-1031*k) e (y/1031)) :
    Slash c m n k (1031/max 47234 ((t:ℚ)*y/e)) (y/1031) := by
  unfold Cut at hc hd
  unfold Slash
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1031-k=(y-1031*k)/1031 := by ring
  rw [hR,max_def]
  split
  · rename_i h
    have hq : 0<(t:ℚ)*y/e := lt_of_lt_of_le (by norm_num) h
    have hq' : (t:ℚ)≠0 := by
      intro h'
      rw [h',zero_mul,zero_div] at hq
      exact hq.false
    refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hd
    by_cases hz : y-1031*k=0
    · simp [hz]
    · push_cast
      field_simp
  · refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hc
    by_cases hz : y-1031*k=0
    · simp [hz]
    · push_cast
      field_simp

theorem Offer.slope (he : 0<e) (h : Offer b u a w l e k y) :
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1031=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      Slash (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1031/κ,y/1031,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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

-- In the second regime, split y / (2*k*(y-1031*k)) into two convex terms.
def Turn (c m n t : ℕ) (x y z r : ℚ) :=
  (m:ℚ)/((x+1)*r)+n/r+(t/(2*x*z)+(1031/2:ℚ)*t/(y*z))<c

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
  have hu := fraction h h' hy hy' hz hz' (show (0:ℚ)≤(1031/2:ℚ)*t by positivity)
  have hs := add_le_add (add_le_add hm hn) (add_le_add ht hu)
  rw [hP,hT,blend.add,blend.add,blend.add] at hs
  exact hs.trans_lt (blend.lt h h' h₀ h₁)

theorem turn_sound (hi : 0 < i) (he : 0<e) (hj : 1031*i<j)
    (h : cutTest c m n (t*j) (i+1) (j-1031*i) (2*i*e) j=true) :
    Turn c m n t i (j-1031*i) e (j/1031) := by
  have hs := cut_sound (Nat.succ_pos i) (Nat.sub_pos_of_lt hj)
    (Nat.mul_pos (Nat.mul_pos (by decide : 0<2) hi) he) ((Nat.zero_le _).trans_lt hj) h
  have ha : (0:ℚ) < i := by exact_mod_cast hi
  have hb : (0:ℚ)<e := by exact_mod_cast he
  have hc : (1031:ℚ)*i<j := by exact_mod_cast hj
  have hd := sub_pos.mpr hc
  unfold Cut at hs
  rw [Nat.cast_sub hj.le] at hs
  push_cast at hs
  unfold Turn
  refine lt_of_eq_of_lt (congrArg₂ (·+·) rfl ?_) hs
  generalize hD : (j:ℚ)-1031*i=D at hd ⊢
  field_simp
  rw [←hD]
  ring

structure OfferF (b u a w l e : ℕ) (k y : ℚ) : Prop where
  step : 0<k
  above : 1031*k<y
  cap : y≤1031*l
  gain : Cut (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (1031*timberBoth b u a w l*47234) (k+1) (y-1031*k) (2062*k) (y/1031)
  bend : Turn (fuel b u) (timberBoth b u a w l) (timberDrift b u l)
    (timberBoth b u a w l*hazard u) k (y-1031*k) e (y/1031)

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
  have hY : blend θ (y/1031) (y'/1031)=blend θ y y'/1031 := by unfold blend;ring
  have hS : blend θ (x+1) (x'+1)=blend θ x x'+1 := by unfold blend;ring
  have hD : blend θ (y-1031*x) (y'-1031*x') = blend θ y y'-1031*blend θ x x' := by unfold blend;ring
  constructor
  · exact blend.pos h h' hx hx'
  · have hd := blend.pos h h' (sub_pos.mpr hy) (sub_pos.mpr hy')
    rw [hD] at hd
    exact sub_pos.mp hd
  · exact (blend.mono h h' h₀.cap h₁.cap).trans_eq (blend.self ..)
  · have hZ : blend θ (2062*x) (2062*x')=2062*blend θ x x' := by unfold blend;ring
    have hr := Cut.interpolate h h' ht ht' (sub_pos.mpr hy) (sub_pos.mpr hy')
      (show 0<2062*x by positivity) (show 0<2062*x' by positivity) (by positivity) (by positivity) h₀.gain h₁.gain
    rwa [hZ,hY,hS,hD] at hr
  · have hr := Turn.interpolate h h' hx hx' (sub_pos.mpr hy) (sub_pos.mpr hy') hz hz (by positivity) (by positivity) h₀.bend h₁.bend
    rwa [hY,hD,blend.self] at hr


def nodeTestF (b u a w l e k y : ℕ) :=
  let m := timberBoth b u a w l
  let n := timberDrift b u l
  decide (0<k ∧ 1031*k<y ∧ y≤1031*l) &&
    cutTest (fuel b u) m n (1031*m*47234) (k+1) (y-1031*k) (2062*k) y &&
    cutTest (fuel b u) m n (m*hazard u*y) (k+1) (y-1031*k) (2*k*e) y

theorem node_soundF (he : 0<e) (h : nodeTestF b u a w l e k j=true) :
    OfferF b u a w l e k j := by
  simp only [nodeTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hk,ha,hb⟩,h₀⟩,h₁⟩ := h
  have hx := cut_sound (Nat.succ_pos k) (Nat.sub_pos_of_lt ha)
    (Nat.mul_pos (by decide : 0<2062) hk) ((Nat.zero_le _).trans_lt ha) h₀
  rw [Nat.cast_succ,Nat.cast_sub ha.le] at hx
  push_cast at hx
  exact ⟨by exact_mod_cast hk,by exact_mod_cast ha,by exact_mod_cast hb,hx,turn_sound hk he ha h₁⟩

def SlashF (c m n k : ℕ) (μ τ : ℚ) :=
  (m:ℚ)/((k+1:ℚ)*τ)+n/τ+m/(μ*(2*k)*(τ-k))<c

theorem slashF (hk : (0:ℚ)<k) (hp : 1031*k<y) (he : 0<e)
    (hc : Cut c m n (1031*m*47234) (k+1:ℚ) (y-1031*k) (2062*k) (y/1031))
    (hd : Turn c m n (m*t) (k:ℚ) (y-1031*k) e (y/1031)) :
    SlashF c m n k (1031/max 47234 ((t:ℚ)*y/e)) (y/1031) := by
  unfold Cut at hc
  unfold Turn at hd
  unfold SlashF
  have hh : 0<y := by linarith
  have hf := sub_pos.mpr hp
  have he' : (0:ℚ)<e := by exact_mod_cast he
  have hR : y/1031-k=(y-1031*k)/1031 := by ring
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
    ∃ κ μ τ : ℚ,47234≤κ ∧ 0<μ ∧ k<τ ∧ τ≤l ∧ 1031=κ*μ ∧
      κ*(μ*τ)=y ∧ hazard u*(μ*τ)≤e ∧
      SlashF (fuel b u) (timberBoth b u a w l) (timberDrift b u l) k μ τ := by
  have h₀ := h.above
  have h₁ := h.cap
  have hy : 0<y := lt_of_le_of_lt (by positivity) h₀
  let κ : ℚ := max 47234 ((hazard u:ℚ)*y/e)
  have hk : 47234≤κ := le_max_left ..
  have hk' : 0<κ := lt_of_lt_of_le (by norm_num) hk
  refine ⟨κ,1031/κ,y/1031,hk,by positivity,by linarith only [h₀],by linarith only [h₁],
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


def pageMixBands (b u a w l e : ℕ) (bands : List LabelChain) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) &&
    bands.all (fun p => chainMix b u a w p.j e p.i p.x p.xs)

theorem pageBands_basic {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true) :
    Basics b u a w l e ∧
    ∀ p ∈ bands, ∀ q ≤ u, ∀ t≤w, Mixed b u a w p.j e q t (p.rate u q t) := by
  rw [pageMixBands,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,hn⟩ := h
  exact ⟨⟨hf,hb,hl,hh,he,ha,ht⟩,fun p hp q hq t htw => bdr_mix he hq htw (hn p hp)⟩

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
    (∑ t ∈ range (w+1),incrementBrook r a w z p f b u q t*v t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e q t k) 0 (l+1) (v t)

theorem brookCard (h : pageMix b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : brookCheck a w z p b u r f q i x c xs=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',hne,oneBand (g:= incrementBrook r a w z p f b u q) (good:= fun t j r => Mixed b u a w j e q t r) (bdr u q i x xs) ?_ (fun t ht => bdr_mix ha'.positive hu ht hc')⟩
  unfold brookCheck at hc
  split at hc
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)


theorem brookCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≠2 ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : bandsCheck (brookPlan a w z p b u r f q) w u q l c bands=true) :
    Brook b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hne,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hval⟩ := pageBands_basic h
  refine ⟨ha',hne,?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e q t r)
    (brookPlan_sound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hne hd hq hu' hb) (by omega)
    (fun p ht => hval p ht q hu) hc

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
    (ρ : K→+*k₀) {bandSpace : Submodule E (Polynomial Φ)}
    {bandA bandB : Submodule E Φ} {bandIndex : ℕ}
    (bandEsc : Banner.Escape bandSpace bandA bandB bandIndex bandIndex)
    (bandLe : bandIndex ≤ l) (bandTop : bandA ≤ Banner.tailView φ a w (w+1))
    (bandLow : bandB ≤ Banner.tailView φ a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀ h ∈ bandSpace, ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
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
  obtain ⟨h,hInBand,h₀,hroof,hguard⟩ :=
    bandEsc.chooseGuarded bandLe bandTop bandLow hsep hd
      ⟨_,ne_of_eq_of_ne g.properties.deriv.var one_ne_zero⟩ (fun _ h₀ hroof =>
        Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof)
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.combined hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk hτ hguard
    (hslant h hInBand)
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem selectBF (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hx : floorCash u₁≤fuel b u₁)
    (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) {bandSpace : Submodule E (Polynomial Φ)}
    {bandA bandB : Submodule E Φ} {bandIndex : ℕ}
    (bandEsc : Banner.Escape bandSpace bandA bandB bandIndex bandIndex)
    (bandLe : bandIndex ≤ l) (bandTop : bandA ≤ Banner.tailView φ a w (w+1))
    (bandLow : bandB ≤ Banner.tailView φ a w (n+1))
    (hsmall : b*a<2130706433) (hl : l<4000000)
    (hμ : 0<μ) (hk₀ : 0<k) (hk : (k:ℚ)<τ) (hτ : τ≤l)
    (hu : Banner.width H*n<6*radius u₁*(k+1))
    (hslant : ∀ h ∈ bandSpace, ∀z∈clearSet H J I₀,slanted φ (J z) μ τ (algebraMap E Φ (lifted E (ρ z))) h) :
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
  obtain ⟨h,hInBand,h₀,hroof,hguard⟩ :=
    bandEsc.chooseGuarded bandLe bandTop bandLow hsep hd
      ⟨_,ne_of_eq_of_ne g.properties.deriv.var one_ne_zero⟩ (fun _ h₀ hroof =>
        Plane.guarded hφ hf hsep hd hb hsmall hv hu h₀ hroof)
  obtain ⟨_,_,hu₀,_,_,_,hs,ht,_⟩ := bounds hp
  let ζ : K →+* E := (lifted E).comp ρ
  have hz : ∀ z,g.d (ζ z)=0 := fun _ => g.properties.deriv.constant _
  have hsum := hSet.facet hf hd ζ.injective hz
    (fun z he => g.jets.aligned z (hh.inside (mem_filter.mp he).1))
    le_rfl (show u₁-3+1 ≤ u₁-2 by omega) h₀ hroof (hl.trans (by decide)) hμ hk₀ hk hτ hguard
    (hslant h hInBand)
  rw [Tile.timberPrice_eq hB,Tile.timberPrice_eq hB] at hsum
  exact lt_of_lt_of_le (clear_price hh g hn hx).1 hsum

theorem rejectBBands (hh : Full family J H b u₁ I₀) (g : Concrete k₀ family J)
    (hn : budget b u₁<I₀.card) (hp : core b u₁) (hr : ShortEq k₀ H)
    (hx' : b ≤ 20 ∧ 6 ≤ u₁ ∧ u₁ ≤ 7 ∧ 90000000000 ≤ fuel b u₁)
    (htop : Clipped.endWeight H ≤ 1)
    (hm : u₁=5→ pderiv 2 (pderiv 3 H)≠0)
    (hφ : Banner.principal φ H) (hf : Fractions φ.toRingHom)
    (ρ : K→+*k₀) {bandSpace : Submodule E (Polynomial Φ)}
    {bandA bandB : Submodule E Φ} {bandIndex bandPrice : ℕ}
    (bandEsc : Banner.Escape bandSpace bandA bandB bandIndex bandIndex)
    (bandLe : bandIndex ≤ bandPrice) (bandTop : bandA ≤ Banner.tailView φ a w (w+1))
    (bandLow : bandB ≤ Banner.tailView φ a w (n+1)) (bandMax : bandPrice ≤ l)
    (page : Basics b u₁ a w l e)
    (hs : Mixed b u₁ a w bandPrice e (Banner.width H) n r)
    (hd : d≤1031) (he : e≤m)
    (ht : ∀ h ∈ bandSpace, ∀z∈clearSet H J I₀,∀ i j : ℕ,47234*j+d*i≤r → hazard u₁*j≤m →
      h∈Sprig.touch φ (J z) (algebraMap E Φ (lifted E (ρ z))) i (j+1)) :
    False := by
  rcases hs with hs | hs
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    refine (hcost.toll hp (bandMax.trans_lt page.bound) hμ hk).not_gt
      (select hh g hn page.floor hp hr hx' htop hm hφ hf ρ bandEsc bandLe bandTop bandLow page.small (bandMax.trans_lt page.bound)
        hμ hk hτ hu ?_)
    intro h hInBand z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht h hInBand z hz i j h₅ h₆
  · obtain ⟨k,y,hu,hy,ho⟩ := hs
    obtain ⟨κ,μ,τ,hκ,hμ,hk,hτ,ha,hb,hc,hcost⟩ := ho.slope page.positive
    have hk₀ : 0<k := by exact_mod_cast ho.step
    refine (hcost.toll hp (bandMax.trans_lt page.bound) hμ hk₀ hk).not_gt
      (selectBF hh g hn page.floor hp hr hx' htop hm hφ hf ρ bandEsc bandLe bandTop bandLow page.small (bandMax.trans_lt page.bound)
        hμ hk₀ hk hτ hu ?_)
    intro h hInBand z hz i j hij
    have h₁ : 0<κ := lt_of_lt_of_le (by norm_num) hκ
    have h₂ : (d:ℚ)≤κ*μ := by rw [←ha];exact_mod_cast hd
    have h₃ : κ*(μ*τ)<r+1 := hb.trans_lt hy
    have h₄ : hazard u₁*(μ*τ)≤m := hc.trans (Nat.cast_le.mpr he)
    obtain ⟨h₅,h₆⟩ := Gauge.slant_index h₁ (by exact_mod_cast hκ : (47234:ℕ)≤κ)
      h₂ hμ.le h₃ h₄ hij
    exact ht h hInBand z hz i j h₅ h₆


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

theorem interpolateShoreBands {good : ℕ → ℕ → ℕ → Prop} (hh : Raw.Atom R H) (hD : 0<D.natDegree)
    (hZ : Clipped.endWeight H = t₀) (hQ : topPair H≤r₀) (hp₀ : w-Raw.index H≤q₀-r₀) (hS : topSlope H≤L₁)
    (hs : topSlope H = L₁ ∨ a-H.totalDegree+(w-Raw.index H)≤L₀-L₁)
    (hp : ∀ P ∈ shelf k l a w z q₀ L₀,π P ∈ shelf k l a w z q₀ L₀)
    (hf : ∀ i,Precision (pin i) (msg i) H (μ i)) (hc : Fintype.card ι=262144)
    (hφ : principal φ (toE H))
    (hM : FundedF H.totalDegree (Raw.index H) (altitude (131071+D.natDegree) H)
      D.natDegree l a w z q₀ L₀ t₀ r₀ L₁ m e δ c)
    (ht : ∑ t ∈ range (w+1),
      Clipped.incrementR t₀ a w z H.totalDegree (Raw.index H) (width (toE H)) t*bdr t ≤ (l+1)*c)
    (hpay : ∀ t ≤ w, Pine71.Swell.Bands (good t) 0 (l+1) (bdr t)) :
    ∃ t ≤ w, ∃ j ≤ l, ∃ r, good t j r ∧ ∃ i ≤ j,
      Banner.Escape (towerSpace φ pin msg (fun i => m-e*μ i) H D π l a w
      (131071+D.natDegree)
      (limitAt (131071+D.natDegree) (altitude (131071+D.natDegree) H) m e+D.natDegree*a)
      r) (Clipped.tailViewC φ a w z (w+1)) (Clipped.tailViewC φ a w z (t+1)) i i := by
  have hh' := joint_box.mpr (show H.totalDegree≤H.totalDegree ∧
    Raw.index H≤Raw.index H ∧ Clipped.endWeight H≤t₀ ∧ topPair H≤r₀ ∧ topSlope H≤L₁ from ⟨le_rfl,le_rfl,hZ.le,hQ,hS⟩)
  have h₁ := archive_surplusFlex hh hD hM.labels hM.root hM.rest hh' hp hf hc hM.meter hM.whole hM.extra
  have hr (t : ℕ) := Clipped.roof_incrementR hφ (base_ne hh.prime.ne_zero)
    ((base_degree _).le.trans hM.meter.size) ((base_index _).le.trans hM.meter.width)
    ((Clipped.base_top H).trans hZ) hM.meter.cap l t
  simp_rw [base_degree,base_index] at hr
  obtain ⟨t,hw,j,hj,r,hq,i,hi,esc⟩ := sieveCBands (frame:=Clipped.tailViewC φ a w z) (project_faithful hφ hh) (Or.inl hZ) (Or.inr hp₀) hs store_le
    (Clipped.roof_startC φ l a w z) (Clipped.roof_monoC φ l a w z)
    (fun _ => by infer_instance) (fun t _ => hr t)
    (fun P hP => Clipped.project_capC φ (palette_mono le_rfl (fun _ h => (DoubleCut.caps.mp (caps.mp (stock_le h)).1).1) (store_le hP))) ht hpay h₁
  refine ⟨t,hw,j,hj,r,hq,i,hi,esc.mono ?_⟩
  refine Submodule.span_mono (Set.image_mono ?_)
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
    (∑ t ∈ range (w+1),incrementR r a w z b u q t*f t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Mixed b u a w j e q t k) 0 (l+1) (f t)

theorem streamCard (h : pageMix b u a w l e i x xs=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → rillCheck a w z b u r q i x c xs=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hc'⟩ := page_basic h
  refine ⟨ha',fun q hq hu => oneBand (g:= incrementR r a w z b u q) (good:= fun t j r => Mixed b u a w j e q t r) (bdr u q i x xs) ?_ (fun t ht => bdr_mix ha'.positive (le_min_iff.mp hu).1 ht hc')⟩
  have hk := hc q hq hu
  unfold rillCheck at hk
  split at hk
  · contradiction
  rename_i v hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hk)


theorem streamCardBands {bands : List LabelChain} (h : pageMixBands b u a w l e bands=true)
    (ha : fitsTest a w z=true) (ht : fitsTest (a-b) (w-u) (z-r)=true)
    (ok : 1 ≤ r ∧ r ≤ z ∧ u ≤ 2*b ∧ u ≤ w ∧ b ≤ a)
    (hc : ∀ q,3≤q → q≤min u v → bandsCheck (rillPlan a w z b u r q) w u q l c bands=true) :
    StreamCard b u r v a w z l e c := by
  obtain ⟨hr,hz,hd,hu',hb⟩ := ok
  obtain ⟨ha',hval⟩ := pageBands_basic h
  refine ⟨ha',fun q hq hu => ?_⟩
  exact bands_sound (good:= fun t j r => Mixed b u a w j e q t r)
    (rillPlan_sound (fits_sound ha) (fits_sound ht) (le_min_iff.mp hu).1 hr hz hd hu' hb hq) (by omega)
    (fun p ht => hval p ht q (le_min_iff.mp hu).1) (hc q hq hu)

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
    (∑ t ∈ range (w+1),wideCost a w z p b u r f q t*V t)≤(l+1)*c ∧
      ∀ t≤w,Bands (fun j k => Quote v b u a w j e q t k) 0 (l+1) (V t)

theorem settle (h : pathTest v b u a w l e i x xs=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : wideCheck v a w z p b u r f q i x c xs=true) :
    Settle v b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hd,hq,hu',hb,hq'⟩ := ok
  obtain ⟨ha',hc'⟩ := path_basic h
  refine ⟨ha',oneBand (g:=wideCost a w z p b u r f q) (good:= fun t j k => Quote v b u a w j e q t k) (bdr v q i x xs) ?_ (fun t ht => path_quote ha'.positive hu ht hc')⟩
  unfold wideCheck at hc
  split at hc
  · contradiction
  rename_i y hv
  rw [range_eq_Ico]
  exact (RowPlan.scaled_sound
    (wideSound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hd hq hu' hb)
    (Nat.zero_le _) (by omega) hv).trans (of_decide_eq_true hc)


def pathTestBands (v b u a w l e : ℕ) (bands : List LabelChain) :=
  decide (floorCash u≤fuel b u ∧ b*a<2130706433 ∧ a≤l ∧ l<4000000 ∧
    0<e ∧ w≤a ∧ w-u≤a-b) &&
    bands.all (fun p => pathCheck v b u a w p.j e p.i p.x p.xs)

theorem settleBands {bands : List LabelChain} (h : pathTestBands v b u a w l e bands=true)
    (ok : w≤a ∧ w≤2*p+z ∧ w≤3*p ∧ w-u≤a-b ∧ w-u≤2*(p-f)+(z-r) ∧ w-u≤3*(p-f) ∧
      q≤u ∧ q≤2*f+r ∧ r≤z ∧ 2*f≤q ∧ f≤p ∧ f≤b ∧ q≤3*f ∧ u≤w ∧ b≤a ∧ 3≤q)
    (hc : bandsCheck (brookPlan a w z p b u r f q) w v q l c bands=true) :
    Settle v b u r f q a w z p l e c := by
  obtain ⟨h₀,h₁,h₂,h₃,h₄,h₅,hu,hr,hz,hi,hf,hd,hq,hu',hb,hq'⟩ := ok
  rw [pathTestBands,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨hf₀,hm,hl,hh,he,hw,ht⟩,hs⟩ := h
  exact ⟨⟨hf₀,hm,hl,hh,he,hw,ht⟩,
    bands_sound (good:= fun t j k => Quote v b u a w j e q t k)
      (wideSound ⟨h₀,h₁,h₂⟩ ⟨h₃,h₄,h₅⟩ hu hr hz hi hf hd hq hu' hb)
      (by omega) (fun n hn t htw => path_quote he hu htw (hs n hn)) hc⟩

end Pine71.Swell.Timber
end
end UnitBirchPath

section UnitBirch6x3r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x3r1p2q5m4a0 : pathTestBands 5 3 6 345000 141129 3999999 5330 [⟨666666,1753,6555674,[⟨2277,6834704⟩,⟨2976,7249753⟩,⟨4607,8338360⟩,⟨6238,8746327⟩,⟨8414,10383559⟩,⟨9013,10886284⟩,⟨9813,11579834⟩,⟨10613,12293393⟩,⟨11680,13269056⟩,⟨12479,14013719⟩,⟨13546,15022827⟩,⟨14613,16045318⟩,⟨16036,17425129⟩,⟨17902,19255641⟩,⟨20391,21724012⟩,⟨22880,24213736⟩,⟨24302,25643200⟩,⟨26199,27556362⟩,⟨29698,31099498⟩,⟨31698,33131118⟩,⟨34365,35845794⟩,⟨36365,37884920⟩,⟨39032,40607747⟩,⟨41699,43334012⟩,⟨45255,46973329⟩,⟨49921,51754476⟩,⟨56144,58138682⟩,⟨62366,64528192⟩,⟨65922,68182079⟩,⟨70664,73056549⟩]⟩,⟨1333332,1753,8953277,[⟨2277,9174591⟩,⟨2976,9531417⟩,⟨4607,10504397⟩,⟨6238,11597818⟩,⟨8414,12110896⟩,⟨9013,12496260⟩,⟨9813,13055808⟩,⟨10613,13655930⟩,⟨11680,14504908⟩,⟨12479,15169138⟩,⟨13546,16085879⟩,⟨14613,17029702⟩,⟨16036,18321123⟩,⟨17902,20057297⟩,⟨20391,22427002⟩,⟨22880,24839728⟩,⟨24302,26232341⟩,⟨26199,28102617⟩,⟨29698,31581110⟩,⟨31698,33582226⟩,⟨34365,36261776⟩,⟨36365,38277956⟩,⟨39032,40973856⟩,⟨41699,43676650⟩,⟨45255,47288989⟩,⟨49921,52040582⟩,⟨56144,58393031⟩,⟨62366,64757137⟩,⟨65922,68398662⟩,⟨70664,73258584⟩]⟩,⟨1999999,1753,10844710,[⟨2277,11015701⟩,⟨2976,11327367⟩,⟨4607,12225380⟩,⟨6238,13456466⟩,⟨8414,13850003⟩,⟨9013,14116932⟩,⟨9813,14541153⟩,⟨10613,15026658⟩,⟨11680,15747605⟩,⟨12479,16330554⟩,⟨13546,17153974⟩,⟨14613,18018353⟩,⟨16036,19220565⟩,⟨17902,20861602⟩,⟨20391,23131911⟩,⟨22880,25467150⟩,⟨24302,26822704⟩,⟨26199,28649875⟩,⟨29698,32063443⟩,⟨31698,34033940⟩,⟨34365,36678246⟩,⟨36365,38671410⟩,⟨39032,41340311⟩,⟨41699,44019579⟩,⟨45255,47604882⟩,⟨49921,52326866⟩,⟨56144,58647511⟩,⟨62366,64986180⟩,⟨65922,68615329⟩,⟨70664,73460689⟩]⟩,⟨2666666,1753,12472251,[⟨2277,12595039⟩,⟨2976,12865714⟩,⟨4607,13702687⟩,⟨6238,14681347⟩,⟨8414,16120051⟩,⟨9013,16120051⟩,⟨9813,16120051⟩,⟨10613,16403555⟩,⟨11680,16995675⟩,⟨12479,17496797⟩,⟨13546,18226248⟩,⟨14613,19010623⟩,⟨16036,20123004⟩,⟨17902,21668270⟩,⟨20391,23838572⟩,⟨22880,26095901⟩,⟨24302,27414214⟩,⟨26199,29198083⟩,⟨29698,32546465⟩,⟨31698,34486236⟩,⟨34365,37095187⟩,⟨36365,39065271⟩,⟨39032,41707104⟩,⟨41699,44362790⟩,⟨45255,47921003⟩,⟨49921,52613325⟩,⟨56144,58902119⟩,⟨62366,65215320⟩,⟨65922,68832080⟩,⟨70664,73662865⟩]⟩,⟨3333332,1753,13930777,[⟨2277,14006162⟩,⟨2976,14237710⟩,⟨4607,15020286⟩,⟨6238,15959534⟩,⟨8414,17349521⟩,⟨9013,17378488⟩,⟨9813,17530524⟩,⟨10613,17785204⟩,⟨11680,18248029⟩,⟨12479,18666976⟩,⟨13546,19302016⟩,⟨14613,20005984⟩,⟨16036,21028064⟩,⟨17902,22477053⟩,⟨20391,24546839⟩,⟨22880,26725890⟩,⟨24302,28006798⟩,⟨26199,29747188⟩,⟨29698,33030147⟩,⟨31698,34939093⟩,⟨34365,37512584⟩,⟨36365,39459526⟩,⟨39032,42074224⟩,⟨41699,44706278⟩,⟨45255,48237346⟩,⟨49921,52899957⟩,⟨56144,59156853⟩,⟨62366,65444556⟩,⟨65922,69048914⟩,⟨70664,73865109⟩]⟩,⟨3999999,1753,15269183,[⟨2277,15297472⟩,⟨2976,15490862⟩,⟨4607,16222774⟩,⟨6238,17127806⟩,⟨8414,18477566⟩,⟨9013,19015923⟩,⟨9813,19031638⟩,⟨10613,19170588⟩,⟨11680,19503854⟩,⟨12479,19840407⟩,⟨13546,20380737⟩,⟨14613,21004007⟩,⟨16036,21935429⟩,⟨17902,23287738⟩,⟨20391,25256583⟩,⟨22880,27357037⟩,⟨24302,28600396⟩,⟨26199,30297147⟩,⟨29698,33514462⟩,⟨31698,35392489⟩,⟨34365,37930424⟩,⟨36365,39854166⟩,⟨39032,42441666⟩,⟨41699,45050037⟩,⟨45255,48553909⟩,⟨49921,53186760⟩,⟨56144,59411714⟩,⟨62366,65673888⟩,⟨65922,69265830⟩,⟨70664,74067423⟩]⟩]=true := by decide +kernel
theorem leaf6x3r1p2q5m4a0q5 : Settle 5 3 6 1 2 5 345000 141129 37021 61478 3999999 5330 70922185040793975434387 := by
  apply settleBands lane6x3r1p2q5m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x3r1p2q5m4

section UnitBirch6x3r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x3r1p3q6m4a0 : pathTestBands 5 3 6 345000 142647 3999999 5335 [⟨999999,1772,7867113,[⟨2302,8119975⟩,⟨3009,8508932⟩,⟨4659,9545876⟩,⟨6309,9962619⟩,⟨8510,11323848⟩,⟨9116,11776674⟩,⟨9924,12413571⟩,⟨10732,13080400⟩,⟨11811,14006782⟩,⟨12619,14721573⟩,⟨13697,15697171⟩,⟨14775,16692780⟩,⟨16213,18045053⟩,⟨18099,19850237⟩,⟨20615,22298344⟩,⟨23130,24777359⟩,⟨24567,26204319⟩,⟨26485,28118184⟩,⟨30022,31668935⟩,⟨32043,33707324⟩,⟨34738,36433726⟩,⟨36759,38483302⟩,⟨39454,41221850⟩,⟨42149,43965521⟩,⟨45744,47631853⟩,⟨50460,52450105⟩,⟨56749,58886838⟩,⟨63037,65331977⟩,⟨66631,69018998⟩,⟨71423,73937907⟩]⟩,⟨1999999,1772,10867464,[⟨2302,11043094⟩,⟨3009,11360690⟩,⟨4659,12272916⟩,⟨6309,13473299⟩,⟨8510,13907360⟩,⟨9116,14184272⟩,⟨9924,14620528⟩,⟨10732,15117417⟩,⟨11811,15853741⟩,⟨12619,16447874⟩,⟨13697,17285060⟩,⟨14775,18162812⟩,⟨16213,19382678⟩,⟨18099,21046594⟩,⟨20615,23347041⟩,⟨23130,25710949⟩,⟨24567,27082838⟩,⟨26485,28932602⟩,⟨30022,32386807⟩,⟨32043,34379671⟩,⟨34738,37053663⟩,⟨36759,39069009⟩,⟨39454,41767396⟩,⟨42149,44476067⟩,⟨45744,48102157⟩,⟨50460,52876344⟩,⟨56749,59265745⟩,⟨63037,65673024⟩,⟨66631,69341622⟩,⟨71423,74238856⟩]⟩,⟨2999999,1772,13243037,[⟨2302,13347091⟩,⟨3009,13604172⟩,⟨4659,14427388⟩,⟨6309,15400081⟩,⟨8510,16833566⟩,⟨9116,16833566⟩,⟨9924,16842832⟩,⟨10732,17168297⟩,⟨11811,17712717⟩,⟨12619,18184943⟩,⟨13697,18882245⟩,⟨14775,19640878⟩,⟨16213,20726945⟩,⟨18099,22248176⟩,⟨20615,24399607⟩,⟨23130,26647470⟩,⟨24567,27963882⟩,⟨26485,29749112⟩,⟨30022,33106196⟩,⟨32043,35053300⟩,⟨34738,37674637⟩,⟨36759,39655609⟩,⟨39454,42313684⟩,⟨42149,44987235⟩,⟨45744,48572961⟩,⟨50460,53302970⟩,⟨56749,59644935⟩,⟨63037,66014285⟩,⟨66631,69664430⟩,⟨71423,74539959⟩]⟩,⟨3999999,1772,15294068,[⟨2302,15327831⟩,⟨3009,15527637⟩,⟨4659,16273656⟩,⟨6309,17192954⟩,⟨8510,18562530⟩,⟨9116,19043636⟩,⟨9924,19075164⟩,⟨10732,19228651⟩,⟨11811,19580333⟩,⟨12619,19930010⟩,⟨13697,20486592⟩,⟨14775,21125329⟩,⟨16213,22076670⟩,⟨18099,23454203⟩,⟨20615,25455579⟩,⟨23130,27586635⟩,⟨24567,28847229⟩,⟨26485,30567552⟩,⟨30022,33827010⟩,⟨32043,35728141⟩,⟨34738,38296601⟩,⟨36759,40243067⟩,⟨39454,42860686⟩,⟨42149,45499007⟩,⟨45744,49044254⟩,⟨50460,53729973⟩,⟨56749,60024401⟩,⟨63037,66355756⟩,⟨66631,69987421⟩,⟨71423,74841214⟩]⟩]=true := by decide +kernel
theorem leaf6x3r1p3q6m4a0q6 : Settle 5 3 6 1 3 6 345000 142647 37419 71322 3999999 5335 77747694508731523581205 := by
  apply settleBands lane6x3r1p3q6m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x3r1p3q6m4

section UnitBirch6x4r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x4r1p2q5m4a0 : pathTest 5 4 6 345000 134826 3440230 5554 1779 14113442 [⟨2311,14190798⟩,⟨3021,14426690⟩,⟨3730,14738818⟩,⟨4677,15222221⟩,⟨6333,16176521⟩,⟨8542,17588382⟩,⟨9114,17603825⟩,⟨9877,17743375⟩,⟨10639,17976476⟩,⟨11657,18402067⟩,⟨12419,18788519⟩,⟨13437,19376482⟩,⟨14454,20029764⟩,⟨15811,20981809⟩,⟨17591,22336681⟩,⟨19965,24278736⟩,⟨22339,26329551⟩,⟨23695,27537042⟩,⟨25505,29180721⟩,⟨28842,32284946⟩,⟨30749,34091968⟩,⟨33293,36531183⟩,⟨37744,40858781⟩,⟨40287,43357350⟩,⟨43679,46712539⟩,⟨48130,51145722⟩,⟨54065,57097016⟩,⟨59999,63080574⟩,⟨63390,66511222⟩,⟨67913,71097306⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a0q5 : Settle 5 4 6 1 2 5 345000 134826 35967 59465 3440230 5554 69750309110155465103467 := by
  apply settle lane6x4r1p2q5m4a0 <;> decide +kernel
theorem lane6x4r1p2q5m4a1 : pathTest 5 4 6 345000 134308 3508650 4927 1793 14243827 [⟨2329,14321089⟩,⟨3044,14558040⟩,⟨3759,14872399⟩,⟨4714,15359512⟩,⟨6383,16320805⟩,⟨8610,17743581⟩,⟨9174,17763822⟩,⟨9926,17896903⟩,⟨10678,18121510⟩,⟨11682,18533335⟩,⟨12434,18908650⟩,⟨13437,19479938⟩,⟨14440,20116480⟩,⟨15778,21045481⟩,⟨17533,22369745⟩,⟨19874,24271341⟩,⟨22214,26281299⟩,⟨23552,27466954⟩,⟨25336,29080019⟩,⟨28627,32130381⟩,⟨30508,33907333⟩,⟨33016,36305604⟩,⟨37405,40563470⟩,⟨39913,43023076⟩,⟨43258,46326411⟩,⟨47647,50691839⟩,⟨53499,56553305⟩,⟨59351,62448785⟩,⟨62695,65829223⟩,⟨67154,70347252⟩]=true := by decide +kernel
theorem leaf6x4r1p2q5m4a1q5 : Settle 5 4 6 1 2 5 345000 134308 36263 59767 3508650 4927 69787225215109489978542 := by
  apply settle lane6x4r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x4r1p2q5m4

section UnitBirch6x4r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x4r1p3q6m4a0 : pathTest 5 4 6 345000 135206 3508650 5518 1797 14260096 [⟨2334,14338006⟩,⟨3051,14576046⟩,⟨3768,14891606⟩,⟨4725,15380066⟩,⟨6399,16344717⟩,⟨8631,17771284⟩,⟨9204,17786200⟩,⟨9968,17924833⟩,⟨10732,18156972⟩,⟨11751,18580480⟩,⟨12515,18965932⟩,⟨13534,19551750⟩,⟨14553,20203629⟩,⟨15913,21154389⟩,⟨17696,22507475⟩,⟨20074,24448012⟩,⟨22452,26498162⟩,⟨23811,27706237⟩,⟨25623,29349202⟩,⟨28966,32454982⟩,⟨30877,34263816⟩,⟨33425,36704524⟩,⟨37883,41035468⟩,⟨40430,43536287⟩,⟨43828,46895436⟩,⟨48286,51333377⟩,⟨54231,57292259⟩,⟨60176,63284915⟩,⟨63573,66720650⟩,⟨68103,71312663⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a0q6 : Settle 5 4 6 1 3 6 345000 135206 36333 63635 3508650 5518 74323983822928457658902 := by
  apply settle lane6x4r1p3q6m4a0 <;> decide +kernel
theorem lane6x4r1p3q6m4a1 : pathTest 5 4 6 345000 134878 3508650 4878 1794 14254139 [⟨2330,14331290⟩,⟨3046,14568501⟩,⟨3762,14883301⟩,⟨4717,15370412⟩,⟨6388,16332854⟩,⟨8616,17756275⟩,⟨9182,17776833⟩,⟨9938,17911034⟩,⟨10694,18137541⟩,⟨11702,18552123⟩,⟨12458,18930328⟩,⟨13466,19505708⟩,⟨14474,20146664⟩,⟨15818,21081408⟩,⟨17582,22414378⟩,⟨19934,24327179⟩,⟨22286,26349408⟩,⟨23630,27541381⟩,⟨25422,29162883⟩,⟨28729,32229981⟩,⟨30619,34016377⟩,⟨33139,36427240⟩,⟨37549,40707126⟩,⟨40069,43179300⟩,⟨43429,46498385⟩,⟨47839,50885747⟩,⟨53719,56776412⟩,⟨59599,62701045⟩,⟨62959,66098125⟩,⟨67439,70637988⟩]=true := by decide +kernel
theorem leaf6x4r1p3q6m4a1q6 : Settle 5 4 6 1 3 6 345000 134878 36680 58429 3508650 4878 74118788296711163551247 := by
  apply settle lane6x4r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x4r1p3q6m4

section UnitBirch6x5r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x5r1p2q5m4a0 : pathTest 5 5 6 345000 135396 3391060 5581 1872 14844097 [⟨2431,14925511⟩,⟨3178,15173719⟩,⟨3924,15502139⟩,⟨4920,16010535⟩,⟨6662,17014334⟩,⟨8985,18498962⟩,⟨9555,18511154⟩,⟨10316,18643670⟩,⟨11077,18866829⟩,⟨12092,19275863⟩,⟨12852,19648971⟩,⟨13867,20218455⟩,⟨14881,20853318⟩,⟨16235,21782210⟩,⟨18010,23107839⟩,⟨20378,25015001⟩,⟨22745,27033931⟩,⟨24098,28225607⟩,⟨25903,29848821⟩,⟨29232,32920313⟩,⟨31134,34710126⟩,⟨33671,37127824⟩,⟨38110,41421917⟩,⟨40646,43903001⟩,⟨44029,47236819⟩,⟨48468,51644063⟩,⟨54387,57563898⟩,⟨60306,63519708⟩,⟨63688,66935016⟩,⟨68198,71500501⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a0q5 : Settle 5 5 6 1 2 5 345000 135396 36561 60696 3391060 5581 74601616703238772815113 := by
  apply settle lane6x5r1p2q5m4a0 <;> decide +kernel
theorem lane6x5r1p2q5m4a1 : pathTest 5 5 6 345000 132221 3440230 4869 1874 14886381 [⟨2434,14967088⟩,⟨3182,15214966⟩,⟨3929,15543384⟩,⟨4927,16052379⟩,⟨6671,17056753⟩,⟨8998,18543251⟩,⟨9548,18560402⟩,⟨10282,18681997⟩,⟨11016,18889216⟩,⟨11995,19271607⟩,⟨12728,19621923⟩,⟨13707,20158418⟩,⟨14685,20758253⟩,⟨15991,21638332⟩,⟨17703,22897750⟩,⟨19987,24714678⟩,⟨22270,26642483⟩,⟨23575,27781964⟩,⟨25315,29334687⟩,⟨28525,32277198⟩,⟨30360,33994476⟩,⟨32807,36315139⟩,⟨37088,40439745⟩,⟨39535,42825656⟩,⟨42798,46031698⟩,⟨47079,50271376⟩,⟨52788,55969374⟩,⟨58497,61704194⟩,⟨61759,64993532⟩,⟨66110,69392362⟩]=true := by decide +kernel
theorem leaf6x5r1p2q5m4a1q5 : Settle 5 5 6 1 2 5 345000 132221 36592 59790 3440230 4869 71006851236879604493897 := by
  apply settle lane6x5r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x5r1p2q5m4

section UnitBirch6x5r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x5r1p3q6m4a0 : pathTest 5 5 6 345000 135965 3440230 5561 1886 14963062 [⟨2450,15045018⟩,⟨3203,15295146⟩,⟨3955,15626169⟩,⟨4959,16138617⟩,⟨6715,17150450⟩,⟨9057,18647202⟩,⟨9629,18659223⟩,⟨10393,18791723⟩,⟨11156,19014656⟩,⟨12175,19423991⟩,⟨12938,19797543⟩,⟨13957,20367894⟩,⟨14975,21003919⟩,⟨16333,21933814⟩,⟨18115,23262539⟩,⟨20491,25173624⟩,⟨22867,27198044⟩,⟨24224,28392126⟩,⟨26035,30019364⟩,⟨29376,33099739⟩,⟨31285,34895059⟩,⟨33831,37320051⟩,⟨38286,41627727⟩,⟨40831,44116694⟩,⟨44226,47461253⟩,⟨48681,51883163⟩,⟨54621,57822656⟩,⟨60561,63798492⟩,⟨63955,67225373⟩,⟨68482,71807418⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a0q6 : Settle 5 5 6 1 3 6 345000 135965 36713 64154 3440230 5561 79264729178012095441395 := by
  apply settle lane6x5r1p3q6m4a0 <;> decide +kernel
theorem lane6x5r1p3q6m4a1 : pathTest 5 5 6 345000 132221 3440230 4779 1874 14886381 [⟨2434,14967088⟩,⟨3182,15214966⟩,⟨3929,15543384⟩,⟨4927,16052379⟩,⟨6671,17056753⟩,⟨8998,18543251⟩,⟨9548,18560402⟩,⟨10282,18681997⟩,⟨11016,18889216⟩,⟨11995,19271607⟩,⟨12728,19621923⟩,⟨13707,20158418⟩,⟨14685,20758253⟩,⟨15991,21638332⟩,⟨17703,22897750⟩,⟨19987,24714678⟩,⟨22270,26642483⟩,⟨23575,27781964⟩,⟨25315,29334687⟩,⟨28525,32277198⟩,⟨30360,33994476⟩,⟨32807,36315139⟩,⟨37088,40439745⟩,⟨39535,42825656⟩,⟨42798,46031698⟩,⟨47079,50271376⟩,⟨52788,55969374⟩,⟨58497,61704194⟩,⟨61759,64993532⟩,⟨66110,69392362⟩]=true := by decide +kernel
theorem leaf6x5r1p3q6m4a1q6 : Settle 5 5 6 1 3 6 345000 132221 36334 54581 3440230 4779 73945536280897103504032 := by
  apply settle lane6x5r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x5r1p3q6m4

section UnitBirch6x6r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x6r1p2q5m4a0 : pathTest 5 6 6 345000 135257 3508650 5337 1871 14865148 [⟨2430,14945602⟩,⟨3177,15193048⟩,⟨3923,15520959⟩,⟨4919,16028844⟩,⟨6661,17031933⟩,⟨8985,18516397⟩,⟨9549,18534972⟩,⟨10303,18663193⟩,⟨11056,18880632⟩,⟨12062,19281400⟩,⟨12815,19647669⟩,⟨13820,20207145⟩,⟨14825,20832212⟩,⟨16165,21746332⟩,⟨17923,23053133⟩,⟨20268,24934692⟩,⟨22613,26928863⟩,⟨23953,28106075⟩,⟨25740,29709464⟩,⟨29037,32745680⟩,⟨30921,34515734⟩,⟨33433,36906272⟩,⟨37829,41153863⟩,⟨40341,43609092⟩,⟨43692,46908595⟩,⟨48088,51270036⟩,⟨53950,57129444⟩,⟨59812,63025103⟩,⟨63161,66405707⟩,⟨67628,70926024⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a0q5 : Settle 5 6 6 1 2 5 345000 135257 36519 60839 3508650 5337 76748943756816679967930 := by
  apply settle lane6x6r1p2q5m4a0 <;> decide +kernel
theorem lane6x6r1p2q5m4a1 : pathTest 5 6 6 345000 133170 3577067 4723 1884 14963791 [⟨2447,15044987⟩,⟨3198,15293822⟩,⟨3949,15623921⟩,⟨4952,16135379⟩,⟨6705,17144799⟩,⟨9044,18638806⟩,⟨9598,18656467⟩,⟨10337,18779034⟩,⟨11076,18987898⟩,⟨12063,19373877⟩,⟨12802,19727509⟩,⟨13788,20268475⟩,⟨14774,20873866⟩,⟨16089,21760853⟩,⟨17814,23030858⟩,⟨20115,24862550⟩,⟨22416,26806664⟩,⟨23730,27954577⟩,⟨25484,29520495⟩,⟨28718,32486149⟩,⟨30566,34216157⟩,⟨33032,36555513⟩,⟨37346,40712930⟩,⟨39811,43116891⟩,⟨43098,46347101⟩,⟨47411,50619129⟩,⟨53163,56360777⟩,⟨58915,62139396⟩,⟨62202,65454245⟩,⟨66585,69885785⟩]=true := by decide +kernel
theorem leaf6x6r1p2q5m4a1q5 : Settle 5 6 6 1 2 5 345000 133170 37288 60459 3577067 4723 74858303325523785944238 := by
  apply settle lane6x6r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x6r1p2q5m4

section UnitBirch6x6r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x6r1p3q6m4a0 : pathTest 5 6 6 345000 135637 3577067 5303 1890 15017880 [⟨2455,15099168⟩,⟨3210,15349287⟩,⟨3964,15680751⟩,⟨4970,16193767⟩,⟨6730,17207248⟩,⟨9077,18706402⟩,⟨9642,18724852⟩,⟨10397,18852147⟩,⟨11152,19068619⟩,⟨12159,19467334⟩,⟨12913,19832077⟩,⟨13920,20389934⟩,⟨14926,21012919⟩,⟨16269,21925625⟩,⟨18030,23230482⟩,⟨20379,25110307⟩,⟨22728,27103596⟩,⟨24070,28280378⟩,⟨25860,29883799⟩,⟨29162,32920373⟩,⟨31049,34691140⟩,⟨33566,37083935⟩,⟨37970,41335571⟩,⟨40486,43792915⟩,⟨43842,47095227⟩,⟨48245,51461233⟩,⟨54117,57328006⟩,⟨59988,63230558⟩,⟨63343,66616150⟩,⟨67818,71143291⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a0q6 : Settle 5 6 6 1 3 6 345000 135637 36622 60603 3577067 5303 81436955331376895771120 := by
  apply settle lane6x6r1p3q6m4a0 <;> decide +kernel
theorem lane6x6r1p3q6m4a1 : pathTest 5 6 6 345000 134119 3577067 4647 1887 14984628 [⟨2451,15066081⟩,⟨3203,15315332⟩,⟨3955,15645913⟩,⟨4959,16157901⟩,⟨6715,17169074⟩,⟨9057,18665033⟩,⟨9615,18682806⟩,⟨10361,18807386⟩,⟨11106,19019210⟩,⟨12100,19409849⟩,⟨12845,19767868⟩,⟨13839,20315295⟩,⟨14833,20927654⟩,⟨16159,21824717⟩,⟨17898,23108280⟩,⟨20217,24958147⟩,⟨22536,26920788⟩,⟨23861,28080006⟩,⟨25629,29660491⟩,⟨28890,32654219⟩,⟨30753,34399918⟩,⟨33238,36759257⟩,⟨37586,40952326⟩,⟨40070,43376219⟩,⟨43384,46634613⟩,⟨47732,50943172⟩,⟨53530,56732797⟩,⟨59328,62559320⟩,⟨62641,65901225⟩,⟨67059,70369148⟩]=true := by decide +kernel
theorem leaf6x6r1p3q6m4a1q6 : Settle 5 6 6 1 3 6 345000 134119 35830 53782 3577067 4647 78514029516788124577804 := by
  apply settle lane6x6r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x6r1p3q6m4

section UnitBirch6x7r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x7r1p2q5m4a0 : pathTestBands 5 7 6 345000 133313 3999999 5116 [⟨1999999,1802,10311242,[⟨2341,10510057⟩,⟨3060,10850784⟩,⟨3779,11239871⟩,⟨4739,11807447⟩,⟨6417,12891667⟩,⟨8655,13429475⟩,⟨9217,13728958⟩,⟨9968,14179162⟩,⟨10718,14674770⟩,⟨11719,15392429⟩,⟨12469,15963697⟩,⟨13470,16761690⟩,⟨14471,17592498⟩,⟨15806,18740679⟩,⟨17557,20299853⟩,⟨19892,22447130⟩,⟨22227,24649529⟩,⟨23561,25926153⟩,⟨25341,27645897⟩,⟨28624,30855646⟩,⟨30500,32706796⟩,⟨33003,35191404⟩,⟨37381,39568260⟩,⟨39883,42083146⟩,⟨43220,45449020⟩,⟨47598,49880801⟩,⟨53436,55811450⟩,⟨59274,61759530⟩,⟨62610,65164378⟩,⟨67059,69710555⟩]⟩,⟨3999999,1802,14459058,[⟨2341,14531861⟩,⟨3060,14766125⟩,⟨3779,15079500⟩,⟨4739,15566375⟩,⟨6417,16528922⟩,⟨8655,18007662⟩,⟨9217,18021585⟩,⟨9968,18140722⟩,⟨10718,18352368⟩,⟨11719,18748245⟩,⟨12469,19112709⟩,⟨13470,19671094⟩,⟨14471,20295977⟩,⟨15806,21210807⟩,⟨17557,22518650⟩,⟨19892,24400797⟩,⟨22227,26394695⟩,⟨23561,27571054⟩,⟨25341,29173706⟩,⟨28624,32206215⟩,⟨30500,33973435⟩,⟨33003,36361092⟩,⟨37381,40599898⟩,⟨39883,43049621⟩,⟨43220,46340421⟩,⟨47598,50689784⟩,⟨53436,56531665⟩,⟨59274,62408550⟩,⟨62610,65778703⟩,⟨67059,70284003⟩]⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a0q5 : Settle 5 7 6 1 2 5 345000 133313 38453 61375 3999999 5116 74017707328042003260672 := by
  apply settleBands lane6x7r1p2q5m4a0 <;> decide +kernel
theorem lane6x7r1p2q5m4a1 : pathTest 5 7 6 345000 135447 3912300 4624 1807 14353625 [⟨2347,14431459⟩,⟨3068,14670344⟩,⟨3788,14986811⟩,⟨4750,15477323⟩,⟨6432,16445804⟩,⟨8675,17878420⟩,⟨9243,17899134⟩,⟨10002,18033369⟩,⟨10761,18260112⟩,⟨11773,18675329⟩,⟨12531,19053709⟩,⟨13543,19630244⟩,⟨14555,20272663⟩,⟨15905,21210255⟩,⟨17675,22546186⟩,⟨20036,24464461⟩,⟨22397,26492868⟩,⟨23746,27688491⟩,⟨25545,29315385⟩,⟨28864,32392132⟩,⟨30761,34184417⟩,⟨33291,36603993⟩,⟨37718,40899139⟩,⟨40247,43379545⟩,⟨43621,46711765⟩,⟨48047,51114274⟩,⟨53950,57027137⟩,⟨59852,62973252⟩,⟨63225,66383139⟩,⟨67723,70940845⟩]=true := by decide +kernel
theorem leaf6x7r1p2q5m4a1q5 : Settle 5 7 6 1 2 5 345000 135447 38839 61899 3912300 4624 80029309998081540220865 := by
  apply settle lane6x7r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x7r1p2q5m4

section UnitBirch6x7r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x7r1p3q6m4a0 : pathTestBands 5 7 6 345000 133739 3999999 5050 [⟨1999999,1819,10323731,[⟨2362,10526221⟩,⟨3088,10872203⟩,⟨3814,11266586⟩,⟨4782,11840619⟩,⟨6475,12937333⟩,⟨8733,13475680⟩,⟨9293,13778502⟩,⟨10040,14230828⟩,⟨10787,14727834⟩,⟨11783,15445180⟩,⟨12530,16015957⟩,⟨13526,16811733⟩,⟨14522,17639637⟩,⟨15851,18783771⟩,⟨17594,20336672⟩,⟨19919,22475263⟩,⟨22243,24667402⟩,⟨23571,25938247⟩,⟨25343,27650145⟩,⟨28611,30844898⟩,⟨30478,32686944⟩,⟨32969,35159326⟩,⟨37327,39515640⟩,⟨39817,42018165⟩,⟨43139,45368533⟩,⟨47497,49779616⟩,⟨53309,55683321⟩,⟨59120,61603431⟩,⟨62441,64992733⟩,⟨66869,69517165⟩]⟩,⟨3999999,1819,14470048,[⟨2362,14547537⟩,⟨3088,14787416⟩,⟨3814,15106133⟩,⟨4782,15599344⟩,⟨6475,16573620⟩,⟨8733,18018972⟩,⟨9293,18041694⟩,⟨10040,18169293⟩,⟨10787,18386908⟩,⟨11783,18787420⟩,⟨12530,19154053⟩,⟨13526,19713234⟩,⟨14522,20337522⟩,⟨15851,21250498⟩,⟨17594,22554092⟩,⟨19919,24429212⟩,⟨22243,26413953⟩,⟨23571,27584948⟩,⟨25343,29180160⟩,⟨28611,32198144⟩,⟨30478,33956434⟩,⟨32969,36332012⟩,⟨37327,40550351⟩,⟨39817,42987724⟩,⟨43139,46262974⟩,⟨47497,50591559⟩,⟨53309,56406355⟩,⟨59120,62255135⟩,⟨62441,65609661⟩,⟨66869,70093119⟩]⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a0q6 : Settle 5 7 6 1 3 6 345000 133739 36404 56855 3999999 5050 77027316892098767636943 := by
  apply settleBands lane6x7r1p3q6m4a0 <;> decide +kernel
theorem lane6x7r1p3q6m4a1 : pathTest 5 7 6 345000 135447 3988590 4537 1824 14493085 [⟨2369,14571478⟩,⟨3097,14812559⟩,⟨3825,15132510⟩,⟨4796,15627608⟩,⟨6494,16605272⟩,⟨8760,18052572⟩,⟨9327,18072388⟩,⟨10085,18205119⟩,⟨10842,18429254⟩,⟨11853,18840827⟩,⟨12610,19216132⟩,⟨13621,19788621⟩,⟨14631,20426344⟩,⟨15979,21358153⟩,⟨17746,22686492⟩,⟨20104,24596048⟩,⟨22462,26616481⟩,⟨23809,27807592⟩,⟨25606,29429362⟩,⟨28921,32497145⟩,⟨30815,34284004⟩,⟨33341,36696674⟩,⟨37761,40980473⟩,⟨40287,43455723⟩,⟨43656,46780405⟩,⟨48076,51174030⟩,⟨53970,57074664⟩,⟨59864,63010086⟩,⟨63232,66413617⟩,⟨67723,70962682⟩]=true := by decide +kernel
theorem leaf6x7r1p3q6m4a1q6 : Settle 5 7 6 1 3 6 345000 135447 36185 54314 3988590 4537 82229726266968704682031 := by
  apply settle lane6x7r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x7r1p3q6m4

section UnitBirch6x8r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x8r1p2q5m4a0 : pathTestBands 5 8 6 345000 133170 3999999 4924 [⟨1999999,1900,11059112,[⟨2468,11263536⟩,⟨3226,11618184⟩,⟨3983,12024333⟩,⟨4994,12617994⟩,⟨6762,13753690⟩,⟨9121,14332829⟩,⟨9674,14615797⟩,⟨10413,15042257⟩,⟨11151,15513177⟩,⟨12136,16197472⟩,⟨12874,16743882⟩,⟨13859,17509275⟩,⟨14843,18307502⟩,⟨16157,19415045⟩,⟨17879,20922153⟩,⟨20177,23005467⟩,⟨22475,25147800⟩,⟨23788,26391707⟩,⟨25539,28068269⟩,⟨28770,31203319⟩,⟨30616,33013190⟩,⟨33078,35443308⟩,⟨37386,39729959⟩,⟨39847,42193855⟩,⟨43130,45493802⟩,⟨47438,49841905⟩,⟨53182,55662983⟩,⟨58926,61503791⟩,⟨62208,64847854⟩,⟨66585,69313720⟩]⟩,⟨3999999,1900,15523383,[⟨2468,15590484⟩,⟨3226,15829563⟩,⟨3983,16154127⟩,⟨4994,16661425⟩,⟨6762,17668022⟩,⟨9121,19342193⟩,⟨9674,19342193⟩,⟨10413,19416236⟩,⟨11151,19590669⟩,⟨12136,19935942⟩,⟨12874,20262732⟩,⟨13859,20771939⟩,⟨14843,21348708⟩,⟨16157,22203275⟩,⟨17879,23436119⟩,⟨20177,25227611⟩,⟨22475,27138816⟩,⟨23788,28271054⟩,⟨25539,29816855⟩,⟨28770,32753018⟩,⟨30616,34468363⟩,⟨33078,36789040⟩,⟨37386,40919253⟩,⟨39847,43309116⟩,⟨43130,46523576⟩,⟨47438,50777593⟩,⟨53182,56497097⟩,⟨58926,62256246⟩,⟨62208,65560456⟩,⟨66585,69979314⟩]⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a0q5 : Settle 5 8 6 1 2 5 345000 133170 36855 60619 3999999 4924 76271640645182555574329 := by
  apply settleBands lane6x8r1p2q5m4a0 <;> decide +kernel
theorem lane6x8r1p2q5m4a1 : pathTestBands 5 8 6 345000 136965 3999999 4501 [⟨1999999,1914,11143127,[⟨2486,11348911⟩,⟨3250,11706308⟩,⟨4013,12115656⟩,⟨5032,12714010⟩,⟨6814,13858720⟩,⟨9191,14442189⟩,⟨9762,14734831⟩,⟨10524,15176141⟩,⟨11286,15664642⟩,⟨12302,16374085⟩,⟨13064,16941188⟩,⟨14080,17734648⟩,⟨15096,18562779⟩,⟨16451,19709939⟩,⟨18228,21271338⟩,⟨20599,23428159⟩,⟨22969,25643971⟩,⟨24324,26930919⟩,⟨26131,28665061⟩,⟨29464,31905415⟩,⟨31369,33776274⟩,⟨33909,36287127⟩,⟨38354,40715653⟩,⟨40894,43261355⟩,⟨44281,46669037⟩,⟨48725,51158005⟩,⟨54652,57168521⟩,⟨60579,63198688⟩,⟨63966,66651359⟩,⟨68482,71260981⟩]⟩,⟨3999999,1914,15641450,[⟨2486,15708876⟩,⟨3250,15949745⟩,⟨4013,16276849⟩,⟨5032,16788156⟩,⟨6814,17802751⟩,⟨9191,19489284⟩,⟨9762,19489284⟩,⟨10524,19569724⟩,⟨11286,19754399⟩,⟨12302,20117834⟩,⟨13064,20461163⟩,⟨14080,20994457⟩,⟨15096,21597979⟩,⟨16451,22489476⟩,⟨18228,23774190⟩,⟨20599,25637460⟩,⟨22969,27621442⟩,⟨24324,28796487⟩,⟨26131,30399748⟩,⟨29464,33441417⟩,⟨31369,35217939⟩,⟨33909,37619701⟩,⟨38354,41892464⟩,⟨40894,44364512⟩,⟨44281,47687241⟩,⟨48725,52082796⟩,⟨54652,57992525⟩,⟨60579,63941736⟩,⟨63966,67354914⟩,⟨68482,71917984⟩]⟩]=true := by decide +kernel
theorem leaf6x8r1p2q5m4a1q5 : Settle 5 8 6 1 2 5 345000 136965 39720 62593 3999999 4501 83449808698639282148125 := by
  apply settleBands lane6x8r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x8r1p2q5m4

section UnitBirch6x8r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x8r1p3q6m4a0 : pathTestBands 5 8 6 345000 136074 3999999 4881 [⟨1999999,1919,11125837,[⟨2492,11333204⟩,⟨3258,11692605⟩,⟨4023,12103842⟩,⟨5045,12704905⟩,⟨6832,13854396⟩,⟨9215,14436063⟩,⟨9775,14725264⟩,⟨10522,15159488⟩,⟨11269,15638917⟩,⟨12265,16334065⟩,⟨13012,16889249⟩,⟨14008,17665677⟩,⟨15004,18475819⟩,⟨16332,19597667⟩,⟨18075,21125904⟩,⟨20399,23235764⟩,⟨22723,25404708⟩,⟨24051,26663978⟩,⟨25823,28362010⟩,⟨29091,31535053⟩,⟨30958,33366514⟩,⟨33449,35826420⟩,⟨37806,40163503⟩,⟨40296,42657230⟩,⟨43617,45996298⟩,⟨47974,50394879⟩,⟨53785,56284965⟩,⟨59596,62194799⟩,⟨62916,65578020⟩,⟨67344,70096442⟩,⟨68037,70804146⟩]⟩,⟨3999999,1919,15613637,[⟨2492,15683498⟩,⟨3258,15926851⟩,⟨4023,16256069⟩,⟨5045,16770147⟩,⟨6832,17789359⟩,⟨9215,19451741⟩,⟨9775,19451741⟩,⟨10522,19538222⟩,⟨11269,19720358⟩,⟨12265,20075971⟩,⟨13012,20411015⟩,⟨14008,20930947⟩,⟨15004,21519169⟩,⟨16332,22387925⟩,⟨18075,23641389⟩,⟨20399,25459188⟩,⟨22723,27396832⟩,⟨24051,28544342⟩,⟨25823,30111443⟩,⟨29091,33085465⟩,⟨30958,34822345⟩,⟨33449,37172710⟩,⟨37806,41353280⟩,⟨40296,43772912⟩,⟨43617,47026443⟩,⟨47974,51330903⟩,⟨53785,57119350⟩,⟨59596,62947479⟩,⟨62916,66290829⟩,⟨67344,70762219⟩,⟨68037,71463119⟩]⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a0q6 : Settle 5 8 6 1 3 6 345000 136074 36285 54431 3999999 4881 83975998589965145883012 := by
  apply settleBands lane6x8r1p3q6m4a0 <;> decide +kernel
theorem lane6x8r1p3q6m4a1 : pathTest 5 8 6 345000 138483 3836010 4458 1934 15362606 [⟨2512,15445885⟩,⟨3284,15701637⟩,⟨4055,16040499⟩,⟨5084,16565116⟩,⟨6884,17601394⟩,⟨9285,19134755⟩,⟨9862,19153405⟩,⟨10633,19283194⟩,⟨11403,19503600⟩,⟨12431,19909978⟩,⟨13201,20281946⟩,⟨14228,20850159⟩,⟨15255,21485409⟩,⟨16626,22416213⟩,⟨18423,23746611⟩,⟨20821,25664315⟩,⟨23218,27697189⟩,⟨24588,28897941⟩,⟨26415,30533803⟩,⟨29786,33632730⟩,⟨31712,35439559⟩,⟨34281,37881155⟩,⟨38775,42218737⟩,⟨41343,44726411⟩,⟨44769,48097070⟩,⟨49263,52552717⟩,⟨55257,58540733⟩,⟨61250,64565416⟩,⟨64674,68020379⟩,⟨69241,72640283⟩]=true := by decide +kernel
theorem leaf6x8r1p3q6m4a1q6 : Settle 5 8 6 1 3 6 345000 138483 36996 55532 3836010 4458 91447200648966467862865 := by
  apply settle lane6x8r1p3q6m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x8r1p3q6m4

section UnitBirch6x9r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x9r1p2q5m4a0 : pathTestBands 5 9 6 345000 139257 3999999 4993 [⟨1999999,1985,11785980,[⟨2579,11993444⟩,⟨3371,12358437⟩,⟨4163,12779180⟩,⟨5219,13394517⟩,⟨7067,14574749⟩,⟨9531,15196524⟩,⟨10090,15469538⟩,⟨10837,15883928⟩,⟨11583,16344242⟩,⟨12579,17016768⟩,⟨13325,17555706⟩,⟨14321,18313188⟩,⟨15316,19105395⟩,⟨16644,20206842⟩,⟨18386,21711032⟩,⟨20709,23794141⟩,⟨23032,25940790⟩,⟨24359,27188505⟩,⟨26130,28872904⟩,⟨29396,32024234⟩,⟨31262,33845101⟩,⟨33751,36291725⟩,⟨38106,40610326⟩,⟨40595,43095111⟩,⟨43914,46422895⟩,⟨48269,50809116⟩,⟨54077,56684838⟩,⟨59884,62581381⟩,⟨63202,65958023⟩,⟨67628,70469013⟩,⟨69628,72509600⟩]⟩,⟨3999999,1985,16562473,[⟨2579,16620647⟩,⟨3371,16860744⟩,⟨4163,17193822⟩,⟨5219,17717278⟩,⟨7067,18760604⟩,⟨9531,20309695⟩,⟨10090,20680306⟩,⟨10837,20680306⟩,⟨11583,20815051⟩,⟨12579,21124961⟩,⟨13325,21428181⟩,⟨14321,21909717⟩,⟨15316,22462605⟩,⟨16644,23289928⟩,⟨18386,24495584⟩,⟨20709,26260078⟩,⟨23032,28153495⟩,⟨24359,29278608⟩,⟨26130,30819112⟩,⟨29396,33751245⟩,⟨31262,35467736⟩,⟨33751,37793343⟩,⟨38106,41938681⟩,⟨40595,44341318⟩,⟨43914,47574189⟩,⟨48269,51855843⟩,⟨54077,57618510⟩,⟨59884,63424081⟩,⟨63202,66756291⟩,⟨67628,71214835⟩,⟨69628,73233919⟩]⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a0q5 : Settle 5 9 6 1 2 5 345000 139257 39552 63407 3999999 4993 90595727399448788506427 := by
  apply settleBands lane6x9r1p2q5m4a0 <;> decide +kernel
theorem lane6x9r1p2q5m4a1 : pathTest 5 9 6 345000 137914 3691100 4800 1997 15861402 [⟨2594,15947472⟩,⟨3390,16211130⟩,⟨4186,16560881⟩,⟨5249,17102742⟩,⟨7107,18172280⟩,⟨9586,19755289⟩,⟨10158,19772312⟩,⟨10921,19895700⟩,⟨11683,20106357⟩,⟨12701,20496766⟩,⟨13463,20855111⟩,⟨14481,21405012⟩,⟨15498,22020883⟩,⟨16855,22925170⟩,⟨18635,24222188⟩,⟨21009,26095923⟩,⟨23383,28087715⟩,⟨24739,29265157⟩,⟨26549,30872350⟩,⟨29886,33918527⟩,⟨31793,35696860⟩,⟨34337,38101976⟩,⟨38788,42379216⟩,⟨41331,44853291⟩,⟨44723,48179671⟩,⟨49174,52580497⟩,⟨55109,58496095⟩,⟨61043,64450389⟩,⟨64434,67866569⟩,⟨68957,72435429⟩]=true := by decide +kernel
theorem leaf6x9r1p2q5m4a1q5 : Settle 5 9 6 1 2 5 345000 137914 40712 63027 3691100 4800 92006222334578933156443 := by
  apply settle lane6x9r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x9r1p2q5m4

section UnitBirch6x9r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x9r1p3q6m4a0 : pathTestBands 5 9 6 353370 143525 3999999 5045 [⟨1333332,1997,9872300,[⟨2594,10132495⟩,⟨3391,10546899⟩,⟨4187,11006625⟩,⟨5250,12150123⟩,⟨7109,12272687⟩,⟨9589,13529560⟩,⟨10156,13907308⟩,⟨10913,14445646⟩,⟨11669,15015088⟩,⟨12679,15815482⟩,⟨13435,16438618⟩,⟨14445,17296975⟩,⟨15454,18178654⟩,⟨16800,19384800⟩,⟨18565,21006712⟩,⟨20920,23223224⟩,⟨23275,25482857⟩,⟨24620,26787940⟩,⟨26415,28542696⟩,⟨29726,31810001⟩,⟨31618,33690857⟩,⟨34141,36211081⟩,⟨38556,40646814⟩,⟨41079,43192904⟩,⟨44443,46597452⟩,⟨48858,51079016⟩,⟨54745,57072447⟩,⟨60632,63080672⟩,⟨63996,66519012⟩,⟨68482,71108729⟩,⟨70582,73258827⟩,⟨71762,74467364⟩]⟩,⟨2666666,1997,13729603,[⟨2594,13884075⟩,⟨3391,14204863⟩,⟨4187,14593889⟩,⟨5250,15176231⟩,⟨7109,16304905⟩,⟨9589,17961553⟩,⟨10156,17961553⟩,⟨10913,17961553⟩,⟨11669,18039303⟩,⟨12679,18593022⟩,⟨13435,19056176⟩,⟨14445,19727379⟩,⟨15454,20446948⟩,⟨16800,21467699⟩,⟨18565,22887960⟩,⟨20920,24889287⟩,⟨23275,26977964⟩,⟨24620,28200306⟩,⟨26415,29857948⟩,⟨29726,32977274⟩,⟨31618,34787645⟩,⟨34141,37226158⟩,⟨38556,41544863⟩,⟨41079,44035462⟩,⟨44443,47375892⟩,⟨48858,51786788⟩,⟨54745,57703814⟩,⟨60632,63650537⟩,⟨63996,67058833⟩,⟨68482,71613095⟩,⟨70582,73748150⟩,⟨71762,74948620⟩]⟩,⟨3999999,1997,16793796,[⟨2594,16847563⟩,⟨3391,17085347⟩,⟨4187,17417550⟩,⟨5250,17941962⟩,⟨7109,18988132⟩,⟨9589,20543375⟩,⟨10156,20918443⟩,⟨10913,20948440⟩,⟨11669,21086484⟩,⟨12679,21391616⟩,⟨13435,21693361⟩,⟨14445,22175573⟩,⟨15454,22731322⟩,⟨16800,23564623⟩,⟨18565,24780936⟩,⟨20920,26564646⟩,⟨23275,28480517⟩,⟨24620,29619266⟩,⟨26415,31178843⟩,⟨29726,34148856⟩,⟨31618,35888164⟩,⟨34141,38244346⟩,⟨38556,42445234⟩,⟨41079,44880011⟩,⟨44443,48155975⟩,⟨48858,52495862⟩,⟨54745,58336165⟩,⟨60632,64221167⟩,⟨63996,67599324⟩,⟨68482,72118028⟩,⟨70582,74237999⟩,⟨71762,75430383⟩]⟩]=true := by decide +kernel
theorem leaf6x9r1p3q6m4a0q6 : Settle 5 9 6 1 3 6 353370 143525 38263 57411 3999999 5045 102873547602331276120600 := by
  apply settleBands lane6x9r1p3q6m4a0 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x9r1p3q6m4

section UnitBirch6x10r1p2q5m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x10r1p2q5m4a0 : pathTestBands 5 10 6 345000 141534 3999999 4876 [⟨1999999,2063,12435068,[⟨2679,12644995⟩,⟨3502,13019611⟩,⟨4324,13452782⟩,⟨5422,14088633⟩,⟨7342,15392659⟩,⟨9902,15972534⟩,⟨11225,16644543⟩,⟨11981,17098154⟩,⟨12990,17763537⟩,⟨13746,18298693⟩,⟨14755,19052521⟩,⟨15763,19842751⟩,⟨17109,20944342⟩,⟨18874,22451487⟩,⟨21228,24543403⟩,⟨23581,26701971⟩,⟨24926,27958724⟩,⟨26720,29655557⟩,⟨30029,32833585⟩,⟨31920,34671630⟩,⟨34442,37142189⟩,⟨36333,39006489⟩,⟨38855,41505868⟩,⟨41377,44017592⟩,⟨44740,47382469⟩,⟨49153,51819258⟩,⟨55037,57763252⟩,⟨60921,63730951⟩,⟨64283,67148905⟩,⟨68767,71714892⟩,⟨70767,73753796⟩]⟩,⟨3999999,2063,17489788,[⟨2679,17540158⟩,⟨3502,17781454⟩,⟨4324,18121649⟩,⟨5422,18660497⟩,⟨7342,19737153⟩,⟨9902,21338040⟩,⟨11225,22220150⟩,⟨11981,22220150⟩,⟨12990,22220150⟩,⟨13746,22486322⟩,⟨14755,22946705⟩,⟨15763,23481803⟩,⟨17109,24290300⟩,⟨18874,25477502⟩,⟨21228,27226916⟩,⟨23581,29112654⟩,⟨24926,30237002⟩,⟨26720,31778337⟩,⟨30029,34719063⟩,⟨31920,36443925⟩,⟨34442,38783145⟩,⟨36333,40561089⟩,⟨38855,42958539⟩,⟨41377,45380901⟩,⟨44740,48642452⟩,⟨49153,52965304⟩,⟨55037,58786027⟩,⟨60921,64654430⟩,⟨64283,68023858⟩,⟨68767,72532551⟩,⟨70767,74548252⟩]⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a0q5 : Settle 5 10 6 1 2 5 345000 141534 40637 64605 3999999 4876 99141831927310915890736 := by
  apply settleBands lane6x10r1p2q5m4a0 <;> decide +kernel
theorem lane6x10r1p2q5m4a1 : pathTest 5 10 6 345000 142658 3619122 4752 2099 16673046 [⟨2726,16763318⟩,⟨3563,17040425⟩,⟨4400,17408120⟩,⟨5517,17977421⟩,⟨7470,19101500⟩,⟨10076,20765449⟩,⟨11453,20907325⟩,⟨12240,21121488⟩,⟨13290,21518709⟩,⟨14076,21883869⟩,⟨15126,22444893⟩,⟨16176,23074616⟩,⟨17576,23999659⟩,⟨19412,25327767⟩,⟨21861,27249039⟩,⟨24310,29293551⟩,⟨25709,30503093⟩,⟨27576,32154504⟩,⟨31020,35288114⟩,⟨32988,37118250⟩,⟨35612,39592935⟩,⟨37580,41470268⟩,⟨40204,43996656⟩,⟨42828,46545128⟩,⟨46327,49971239⟩,⟨50919,54505613⟩,⟨57042,60602100⟩,⟨63165,66740697⟩,⟨66663,70262023⟩,⟨71329,74972175⟩]=true := by decide +kernel
theorem leaf6x10r1p2q5m4a1q5 : Settle 5 10 6 1 2 5 345000 142658 42113 65195 3619122 4752 105132070365331298152451 := by
  apply settle lane6x10r1p2q5m4a1 <;> decide +kernel
end Pine71.Swell.Timber
end UnitBirch6x10r1p2q5m4

section UnitBirch6x10r1p3q6m4
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 80000
namespace Pine71.Swell.Timber

theorem lane6x10r1p3q6m4a0 : pathTest 5 10 6 345000 137534 3619122 4789 2075 16480096 [⟨2695,16569457⟩,⟨3523,16843706⟩,⟨4350,17207089⟩,⟨5454,17769812⟩,⟨7385,18881288⟩,⟨9960,20525487⟩,⟨11282,20656970⟩,⟨12037,20857483⟩,⟨13045,21230729⟩,⟨13800,21574871⟩,⟨14808,22104338⟩,⟨15816,22699734⟩,⟨17160,23575915⟩,⟨18923,24836592⟩,⟨21275,26664196⟩,⟨23626,28611469⟩,⟨24970,29765518⟩,⟨26762,31340885⟩,⟨30068,34333305⟩,⟨31957,36082174⟩,⟨34477,38449450⟩,⟨36366,40245130⟩,⟨38885,42662831⟩,⟨41404,45102520⟩,⟨44764,48384485⟩,⟨49172,52728090⟩,⟨55051,58571556⟩,⟨60929,64456223⟩,⟨64288,67833501⟩,⟨68767,72349966⟩]=true := by decide +kernel
theorem leaf6x10r1p3q6m4a0q6 : Settle 5 10 6 1 3 6 345000 137534 36742 55151 3619122 4789 97184992271807902341852 := by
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
