import ProximityPrize.SubmissionLower.ZoomHingeStage
import ProximityPrize.SubmissionLower.ZoomShiftSupply
set_option linter.all false

set_option autoImplicit false
set_option Elab.async false
set_option linter.unusedSectionVars false

set_option autoImplicit false
set_option maxHeartbeats 3250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/- Applying the smaller of two seed prices to each vertical coefficient. -/
noncomputable section
namespace Iris71.Geo.Radial.Zoom.Mosaic.Hinge
open Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Tilt Beam Flow Ruling
open Iris71.Certificate
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open Atlas71.Physical
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {r : Ticket} {u : Cue} {lo hi h τ a b : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {H : Raw}
variable {v : ℕ → Cue} {z : Fan}

variable {v₁ : ℕ → Cue} {z₁ : Fan} {T : ℕ}

def shiftCheck (lo A B cap wall : ℕ) : Bool :=
  let w := 4*denRoof*880210*wall
  decide (3*100000000*lo*A*B*cap + w*(16165891900*A*B + 12810523*880210*lo*(A+B))
    < w*(57713500*lo*A*B))
def shiftDensity (h a b : ℕ) : ℚ :=
  57713500/100000000 - 161658919/(1000000*h) -
    (12810523/100000000)*(880210/a+880210/b)
theorem shiftDensity_compare {A B c w : ℕ} (hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (hc : shiftCheck lo A B c w = true) :
    3*(c:ℚ) < 4*denRoof*880210*(w:ℚ)*shiftDensity lo A B := by
  have hx := Nat.cast_lt (α:=ℚ) |>.mpr (of_decide_eq_true hc)
  push_cast at hx
  unfold shiftDensity
  have hl' : 0 < (lo:ℚ) := by exact_mod_cast hl
  have ha' : 0 < (A:ℚ) := by exact_mod_cast ha
  have hb' : 0 < (B:ℚ) := by exact_mod_cast hb
  field_simp
  linarith only [hx]
theorem shiftDensity_mono {A B : ℕ} (hl : 0 < lo) (ha : 0 < A) (hb : 0 < B)
    (hh : lo ≤ h) (ha' : A ≤ a) (hb' : B ≤ b) : shiftDensity lo A B ≤ shiftDensity h a b := by
  refine sub_le_sub (sub_le_sub le_rfl ?_) (mul_le_mul_of_nonneg_left
    (add_le_add ?_ ?_) (by norm_num))
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity)
      (mul_le_mul_of_nonneg_left (by exact_mod_cast hh) (by norm_num))
  · exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast ha')
  exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by exact_mod_cast hb')

theorem full_box (q : Tray) :
    finrank Ω (bin q 0 0) = (q.a*q.A)*(q.b*q.B)*15395610651067136 := by
  have hm := bin_six q 0 0
  unfold rawMass at hm
  simp only [Nat.mul_zero,Nat.sub_zero] at hm
  rw [show jets6 880211 289351 = 6*15395610651067136 by decide] at hm
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6)
  rw [hm]; ring

def hybridBox (g : Decoders) (s : K) (t : Finset K) (h : ℕ) (q : Tray) (n : ℕ) : System :=
  Atlas71.Physical.Zoom.hybrid (bin q 0 0) g s t h (q.a*q.A) (q.b*q.B) n (45478+h) (3*h)

def shiftRank (g : Decoders) (s : K) (t : Finset K) (h : ℕ) (q : Tray) :=
  ∑ n ∈ range (Atlas71.Physical.Zoom.horizon (h+0)), (finrank Ω (hybridBox g s t h q n):ℚ)
theorem shiftLower (sp : SupplyPrice7101) (pk : Site g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (ha : 0 < q.a*q.A) (ha' : q.a*q.A < p7000)
    (hb : 0 < q.b*q.B) (hb' : q.b*q.B < p7000) :
    shiftDensity h (q.a*q.A) (q.b*q.B)*h*880210*wall q*q.a*q.b ≤ 6*shiftRank g s t h q := by
  have he := Atlas71.Physical.Zoom.hybrid_supply (bin q 0 0) (full_box q)
    pk.1 pk.2 (by omega) (by omega) hh ha hb
  change shiftDensity h (q.a*q.A) (q.b*q.B)*(h*880210)*(((q.a*q.A:ℕ):ℚ)*((q.b*q.B:ℕ):ℚ)*15395610651067136)
    ≤ shiftRank g s t h q at he
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left he (by norm_num : (0:ℚ) ≤ 6))
  unfold wall
  simp only [Nat.cast_mul,Nat.cast_ofNat]
  ring

theorem basic_floor (hz : z.sound B) (hb : 0 < b)
    (hmin : 18000*denRoof ≤ 3*z.front.d) (hn : n < 18000*h)
    (hj : j ≤ 289350) (e : ℕ) :
    (n+1:ℚ) ≤ mulAt h*z.read b j e := by
  have hm : (n+1:ℚ) ≤ 18000*h := by exact_mod_cast (Nat.succ_le_of_lt hn)
  refine hm.trans (le_trans ?_ (mul_le_mul_of_nonneg_left (Fan.floor hz hb hj) (mul_pos h)))
  unfold mulAt
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ denRoof_pos).mpr
  have hc : (18000:ℚ)*denRoof ≤ 3*z.front.d := by exact_mod_cast hmin
  linarith only [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg h : (0:ℚ) ≤ h),
    show (0:ℚ) ≤ h*z.front.v*j by positivity]

theorem shiftExclude (tp : TrimPrice) (pk : Site g s t h) (hl : 980 ≤ h) (hh : h ≤ 5433)
    (ht : Γ ⊆ t) (l : PlaneLaw P F d) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (hy : 0 < r.y) (hx : r.y ≤ r.x) (hz : z.sound B)
    (arms : ∀ k < z.size, Arm r (z.duo k) A B lo hi h F Γ (z.part k))
    (hz₁ : z₁.sound B)
    (arms₁ : ∀ k < z₁.size, Arm r (z₁.duo k) A B lo hi h F Γ (z₁.part k))
    (hd₀ : z.front.d = z₁.front.d) (hv₀ : z.front.v = z₁.front.v)
    (hb : 0 < planeB F) (hmin : 18000*denRoof ≤ 3*z.front.d) (n i : ℕ) :
    excludes (envelope (fun j e => mulAt h*z.read (planeB F) j e) (fun j e => mulAt h*z₁.read (planeB F) j e)) F
      (hybridBox g s t h (tray F A B) n) (tray F A B) i n := by
  by_cases hn : n < 18000*h
  · intro Q hQ hd Q₀ h₀ he
    have hne : ¬F ∣ Q₀ := by
      rintro ⟨a,rfl⟩
      apply hd
      apply vertical_dvd p.prime p.free p.balance.positive
      have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
      rw [←he,map_mul,vertical_free F p.free,hv,map_zero,zero_mul]
    obtain ⟨a,ha⟩ := support_nonempty.mpr (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))
    have hai : a 2+i ≤ 289350 := by
      have hq := (mem_bin.mp h₀ a ha).2.1
      simp only [tray] at hq
      have hpos := arms 0 hz.1
      obtain ⟨u,_,_,eq,_⟩ := hpos
      have hpy : planeY F = r.y := congrArg Tray.y eq
      rw [hpy] at hq
      have : i ≤ r.y*i := Nat.le_mul_of_pos_left i hy
      omega
    refine ⟨a,ha,le_min ?_ ?_⟩
    · exact basic_floor hz hb hmin hn hai _
    · rw [hd₀] at hmin
      exact basic_floor hz₁ hb hmin hn hai _
  rw [hybridBox,Atlas71.Physical.Zoom.hybrid, if_neg hn]
  exact exclude tp pk hl hh ht l gr p hs hy hx hz arms hz₁ arms₁ hd₀ hv₀ n i

theorem shiftUnder {V : ℕ → System} {z : Fan} {r : ℕ} (l : PlaneLaw P F 1)
    (hl : 0 < lo) (ht : lo ≤ h) (hh : 901 ≤ h)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ planeA F*A) (hb' : b ≤ planeB F*B)
    (pa : 0 < planeA F) (pb : 0 < planeB F) (hB : 0 < B)
    (ok' : z₁.paidFor B) (hcross : Crosses T (z.read (planeB F)) (z₁.read (planeB F)))
    (hv : (z₁.pitch B).v ≤ (z.pitch B).v)
    (ok : z.paidFor B) (hg : (z.pitch B).good (tray F A B) r k = true)
    (hc : shiftCheck lo a b (charge (z.pitch B) (tray F A B) T (z₁.pitch B).v r k) (wall (tray F A B)) = true)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, excludes (envelope (fun j e => mulAt h*z.read (planeB F) j e) (fun j e => mulAt h*z₁.read (planeB F) j e))
      F (V n) (tray F A B) i n) (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) <
      shiftDensity h (planeA F*A) (planeB F*B)*h*880210*wall (tray F A B)*planeA F*planeB F := by
  obtain ⟨hz,hc',hs',hp'⟩ := ok
  have hf := Fan.cost (q:=tray F A B) hz pb hB hc' hs'
  have hf' := Fan.cost (q:=tray F A B) ok'.1 pb hB ok'.2.1 ok'.2.2.1
  have hmin : 1 ≤ mulAt h*pad := by
    have hh' : (901:ℚ) ≤ h := by exact_mod_cast hh
    norm_num [mulAt,pad,denRoof,scale12]
    linarith
  have h₂ : mulAt h*(z.pitch B).v+1 ≤ mulAt h*((denRoof:ℚ)-(z.pitch B).u) := by
    change _ ≤ mulAt h*((denRoof:ℚ)-(↑(denRoof-((z.pitch B).v+pad):ℕ):ℚ))
    rw [Nat.cast_sub hp',Nat.cast_add]
    linarith only [hmin]
  have ht' := Hinge.bound l pa pb (mul_pos h) hu ho (scaled hf (mul_pos h))
    (scaled hf' (mul_pos h)) (scale_crosses hcross (mul_pos h)) hv h₂ hg t
  have hd := shiftDensity_compare hl ha hb hc
  have hw := mul_le_mul_of_nonneg_left (shiftDensity_mono hl ha hb ht ha' hb')
    (show 0 ≤ (4:ℚ)*denRoof*880210*wall (tray F A B) by positivity)
  have hp : 0 < (h:ℚ) := by exact_mod_cast hl.trans_le ht
  have he : mulAt h*(charge (z.pitch B) (tray F A B) T (z₁.pitch B).v r k:ℚ) <
      4*(shiftDensity h (planeA F*A) (planeB F*B)*h*880210*wall (tray F A B)) := by
    rw [mulAt,div_mul_eq_mul_div]
    apply (div_lt_iff₀ denRoof_pos).mpr
    linarith only [mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
  have hu' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (show (0:ℚ) < planeA F by exact_mod_cast pa)) (show (0:ℚ) < planeB F by exact_mod_cast pb)
  linarith only [hu',ht']


def shiftPass (u : Cue) (v v₁ : ℕ → Cue) (r : Ticket) (lo hi T : ℕ) (z z₁ : Fan) :=
  let q := u.box r r.al r.bl
  let d := z.pitch u.B
  let y := (z₁.pitch u.B).v
  u.pre r lo hi && ready u v r lo hi z && ready u v₁ r lo hi z₁ &&
    decide (z.size=z₁.size ∧ z.span=z₁.span ∧ z.front.d=z₁.front.d ∧ z.front.v=z₁.front.v ∧ y ≤ d.v ∧ 18000*denRoof ≤ 3*z.front.d) &&
    (allN z.size fun k => decide (crossesAt T z z₁ k)) && d.good q u.step u.num &&
    shiftCheck lo (r.al*u.A) (r.bl*u.B) (charge d q T y u.step u.num) (wall q)

theorem shiftRegular (tp : TrimPrice) (sp : SupplyPrice7101) (pk : Site g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : shiftPass u v v₁ r lo hi T z z₁ = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [shiftPass,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,hr⟩,hr'⟩,heq⟩,hx'⟩,hgood⟩,hcost⟩ := ok
  obtain ⟨hsz,hsp,hde,hve,hle,hmin⟩ := of_decide_eq_true heq
  obtain ⟨pd,arms⟩ := ready_arms hl hh hx hy hc hbig hr
  obtain ⟨pd',arms'⟩ := ready_arms hl hh hx hy hc hbig hr'
  let q := tray F u.A u.B
  let d := z.pitch u.B
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,Cue.box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : shiftCheck lo (r.al*u.A) (r.bl*u.B) (charge d q T (z₁.pitch u.B).v u.step u.num) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁
  have fit' : Fits (u.tangent lo hi) q h := by rw [eq];exact fit
  have hw := shiftLower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have cross := crossing pd.1 hsz hsp
    (fun k hk => of_decide_eq_true (allN_eq.mp hx' k hk)) hb
  have he := shiftUnder (V:=hybridBox g s t h q) l
    (by omega : 0 < lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
    ha hb hB pd' cross hle pd hg hv (by
      intro n
      rw [hybridBox,Atlas71.Physical.Zoom.hybrid]
      split
      · exact le_rfl
      · exact fit'.layers_le)
    (fun n i _ => shiftExclude tp pk hl' hh' ht l gr p hs hy₀ hxy pd.1 arms pd'.1 arms' hde hve hb hmin n i)
    (Atlas71.Physical.Zoom.horizon (h+0))
  exact he.not_ge hw
theorem shiftValid (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : shiftPass u v v₁ r lo hi T z z₁ = true) : r.validZoom lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [shiftPass,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1.1.1.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := shiftRegular tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
    (fun z h => (mem_filter.mp h).2) ok he
  obtain ⟨lo₀,hi₀,_,_,_,_,_,_,he'⟩ := he
  obtain ⟨fit,_,hsa,hd,hpay⟩ := he' _ _ _ hc hl hh
  rw [← hy] at hsa
  rw [← hx,← hy] at hd hpay
  have hh₁ := bp pk (lo₀.trans hl) (hh.trans hi₀) (hb₁.trans ht) l gr p light
    (fun z h => hz z (hb₁ h)) (fun z h => (mem_filter.mp h).2) hsa (capL_bound hh) hd
  have hm : (reg.card:ℚ)+bad.card = Γ.card := by exact_mod_cast card_filter_add_card_filter_not test
  apply le_of_mul_le_mul_right _ (show (0:ℚ) < Census.scale by norm_num [Census.scale])
  exact hn.trans (hm.symm.trans_le ((add_le_add hh₀ hh₁).trans hpay))

end Iris71.Geo.Radial.Zoom.Mosaic.Hinge
end
