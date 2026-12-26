import ProximityPrize.SubmissionLower.TwiceHillHingeBound
set_option linter.all false

namespace Twice
set_option autoImplicit false
set_option maxHeartbeats 3250000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

/- Applying the smaller of two seed prices to each vertical coefficient. -/
noncomputable section
namespace Iris71.Geo.Radial.Hill.Mosaic.Hinge
open _root_.Twice.Atlas71 Atlas71.Multi Gauss MvPolynomial Module Finset
open Koala73.Geometry
open scoped Classical Pointwise
open Tilt Beam Flow Ruling
open Iris71.Certificate
open ProximityPrize.Benchmark Koala73.Protocol Koala73.Slices Koala73.Slices.Orbit
open _root_.Atlas71.Physical _root_.Twice.Atlas71.Physical
variable {P : Ideal R} {d A B i j n k t : ℕ} {F Q J D N : R} {G : Root F}
variable {q : Tray} {e : Vector5} {U : System}
variable {r : Ticket} {u : Cue} {lo hi h τ a b : ℕ}
variable {g : Decoders} {s : K} {t Γ : Finset K} {H : Raw}
variable {v : ℕ → Cue} {z : Fan}

variable {v₁ : ℕ → Cue} {z₁ : Fan} {T : ℕ}

theorem lift_price {m a b d : ℚ} (hm : 0 ≤ m) (he : d ≤ m*min a b) :
    d ≤ min (m*a) (m*b) := by
  exact le_min (he.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hm))
    (he.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hm))

theorem exclude (tp : TrimPrice) (pk : Site g s t h) (hl : 945 ≤ h) (hh : h ≤ 5392)
    (ht : Γ ⊆ t) (l : PlaneLaw P F d) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (hy : 0 < r.y) (hx : r.y ≤ r.x) (hz : z.sound B)
    (arms : ∀ k < z.size, Arm r (z.duo k) A B lo hi h F Γ (z.part k))
    (hz₁ : z₁.sound B)
    (arms₁ : ∀ k < z₁.size, Arm r (z₁.duo k) A B lo hi h F Γ (z₁.part k))
    (hd₀ : z.front.d = z₁.front.d) (hv₀ : z.front.v = z₁.front.v)
    (n i : ℕ) :
    excludes (envelope (fun j e => mulAt h*z.read (planeB F) j e) (fun j e => mulAt h*z₁.read (planeB F) j e)) F
      (liftSpace g s t h (planeA F*A) (planeB F*B) n) (tray F A B) i n := by
  intro Q hQ hd Q₀ h₀ he
  let j := (vertical F Q).rootMultiplicity G
  let τ := (vertical F Q).natDegree
  have hne : ¬F ∣ Q₀ := by
    rintro ⟨a,rfl⟩
    apply hd
    apply vertical_dvd p.prime p.free p.balance.positive
    have hv : residue F F = 0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
    rw [←he,map_mul,vertical_free F p.free,hv,map_zero,zero_mul]
  have hQ₀ := support_nonempty.mpr (show Q₀ ≠ 0 by rintro rfl;exact hne (dvd_zero _))
  obtain ⟨a,ha,ea⟩ := exists_mem_eq_sup _ hQ₀ (fun e : Vector5 => e 2)
  have hd' : τ ≤ a 2 := by
    unfold τ
    rw [←he,←ea,←degreeOf_eq_sup]
    exact Polynomial.natDegree_map_le.trans (unpack_degree 2 Q₀)
  have hj : j ≤ a 2 := by
    have hu := p.root_le (G:=G) hne
    rw [he,degreeOf_eq_sup,ea] at hu
    exact hu
  let S := Q₀.support.filter (fun e => j ≤ e 2)
  obtain ⟨e,he',ee⟩ := exists_mem_eq_sup _ (show S.Nonempty from
    ⟨a,mem_filter.mpr ⟨ha,hj⟩⟩) (fun u : Vector5 => u 4)
  obtain ⟨hmem,hj'⟩ := mem_filter.mp he'
  let b := planeB F

  let W := envelope (z.read b) (z₁.read b)
  have hchoice : ∃ z₂ : Fan, z₂.sound B ∧ z₂.front.d = z.front.d ∧ z₂.front.v = z.front.v ∧
      (∀ k < z₂.size, Arm r (z₂.duo k) A B lo hi h F Γ (z₂.part k)) ∧
      z₂.read b (e 2+i) (e 4+b*i) = W (e 2+i) (e 4+b*i) := by
    rcases le_total (z.read b (e 2+i) (e 4+b*i)) (z₁.read b (e 2+i) (e 4+b*i)) with h|h
    · exact ⟨z,hz,rfl,rfl,arms,(min_eq_left h).symm⟩
    exact ⟨z₁,hz₁,hd₀.symm,hv₀.symm,arms₁,(min_eq_right h).symm⟩
  obtain ⟨z₂,hZ,hD,hV,hArms,hRead⟩ := hchoice
  let k := z₂.seg b (e 4+b*i)
  have hk : k < z₂.size := Fan.bound_seg hZ b _
  have hgate := hArms k hk
  obtain ⟨u,fit,hbig,eq,hB,link⟩ := hgate
  obtain ⟨e₀,he₀,hj₀,hr⟩ := tp pk hl hh ht l gr p fit hs hbig hQ hd Q₀ h₀ he
  have hr' : e₀ 4 ≤ e 4 :=
    (le_sup (s:=S) (f:=fun y : Vector5 => y 4) (mem_filter.mpr ⟨he₀,hj₀⟩)).trans_eq ee
  have hai : a 2+i ≤ 28892 := by
    have h := (mem_bin.mp h₀ a ha).2.1
    rw [eq] at h
    simp only [Cue.box] at h
    have : i ≤ r.y*i := Nat.le_mul_of_pos_left i hy
    omega
  let m := max (W (a 2+i) (a 4+b*i)) (W (e 2+i) (e 4+b*i))
  have hf : (z₂.front.d:ℚ)+z₂.front.v*((τ:ℚ)+i) ≤ m := by
    rw [hD,hV]
    have ha₀ := Fan.floor hz fit.b (e:=a 4+b*i) hai
    have ha₁ := Fan.floor hz₁ fit.b (e:=a 4+b*i) hai
    rw [←hd₀,←hv₀] at ha₁
    have hboth := le_min ha₀ ha₁
    rw [Nat.cast_add] at hboth
    refine le_trans ?_ (hboth.trans (le_max_left ..))
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (add_le_add (by exact_mod_cast hd') le_rfl) (by positivity))
  have hle : b*(z₂.duo k).K ≤ e 4+b*i := by
    change b*(z₂.span*k) ≤ _
    rw [←Nat.mul_assoc,Nat.mul_comm]
    exact (Nat.mul_le_mul_right _ (min_le_right _ _)).trans (Nat.div_mul_le_self ..)
  have link' : linked (u.beam r lo hi) B (z₂.duo k).front
      (if e 4+b*i < b*(z₂.duo k).K then (z₂.duo k).front else (z₂.duo k).back) := by
    rw [ite_eq_right (not_lt.mpr hle)]
    exact link
  have hlast : (z₂.duo k).read b (e 2+i) (e 4+b*i) ≤ m := by
    have h : z₂.read b (e 2+i) (e 4+b*i) ≤ m := hRead.trans_le (le_max_right ..)
    rw [z₂.as_duo] at h
    exact h
  have ht' := link_pay (hZ.2.2.2 _ hk).1 fit.b link' hr' hj' hf hlast
  have hprice : (n+1:ℚ) ≤ mulAt h*m := by
    refine hr.trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ht' (mul_pos h)))
    have hok : (u.beam r lo hi).check u.B = true := by rw [hB];exact link.1
    rw [eq,←hB,← Cue.short hy hx hok (planeA F)]
    unfold mulAt
    field_simp [denRoof_pos.ne']
    rfl
  rcases le_total (W (a 2+i) (a 4+b*i)) (W (e 2+i) (e 4+b*i)) with hp|hp
  · unfold m at hprice
    rw [max_eq_right hp] at hprice
    exact ⟨e,hmem,lift_price (mul_pos h) hprice⟩
  unfold m at hprice
  rw [max_eq_left hp] at hprice
  exact ⟨a,ha,lift_price (mul_pos h) hprice⟩

theorem under {V : ℕ → System} {z : Fan} {r : ℕ} (l : PlaneLaw P F 1)
    (hl : 0 < lo) (ht : lo ≤ h) (hh : 901 ≤ h)
    (ha : 0 < a) (hb : 0 < b) (ha' : a ≤ planeA F*A) (hb' : b ≤ planeB F*B)
    (pa : 0 < planeA F) (pb : 0 < planeB F) (hB : 0 < B)
    (ok' : z₁.paidFor B) (hcross : Crosses T (z.read (planeB F)) (z₁.read (planeB F)))
    (hv : (z₁.pitch B).v ≤ (z.pitch B).v)
    (ok : z.paidFor B) (hg : (z.pitch B).good (tray F A B) r k = true)
    (hc : costCheck lo a b (charge (z.pitch B) (tray F A B) T (z₁.pitch B).v r k) (wall (tray F A B)) = true)
    (hu : ∀ n, V n ≤ bin (tray F A B) 0 0)
    (ho : ∀ n, ∀ i < r*k, excludes (envelope (fun j e => mulAt h*z.read (planeB F) j e) (fun j e => mulAt h*z₁.read (planeB F) j e))
      F (V n) (tray F A B) i n) (t : ℕ) :
    6*(∑ n ∈ range t, (finrank Ω (V n):ℚ)) <
      density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)*planeA F*planeB F := by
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
  have hd := density_compare hl ha hb hc
  have hw := mul_le_mul_of_nonneg_left (density_mono hl ha hb ht ha' hb')
    (show 0 ≤ (4:ℚ)*denRoof*88021*wall (tray F A B) by positivity)
  have hp : 0 < (h:ℚ) := by exact_mod_cast hl.trans_le ht
  have he : mulAt h*(charge (z.pitch B) (tray F A B) T (z₁.pitch B).v r k:ℚ) <
      4*(density h (planeA F*A) (planeB F*B)*h*88021*wall (tray F A B)) := by
    rw [mulAt,div_mul_eq_mul_div]
    apply (div_lt_iff₀ denRoof_pos).mpr
    linarith only [mul_lt_mul_of_pos_left hd hp,mul_le_mul_of_nonneg_left hw hp.le]
  have hu' := mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right he
    (show (0:ℚ) < planeA F by exact_mod_cast pa)) (show (0:ℚ) < planeB F by exact_mod_cast pb)
  linarith only [hu',ht']


def ready (u : Cue) (v : ℕ → Cue) (r : Ticket) (lo hi : ℕ) (z : Fan) :=
  (allN z.size fun k => (v k).pre r lo hi && decide (Fan.stepOK u (v k) r lo hi z k)) &&
    decide (z.good u.B)

def pass (u : Cue) (v v₁ : ℕ → Cue) (r : Ticket) (lo hi T : ℕ) (z z₁ : Fan) :=
  let q := u.box r r.al r.bl
  let d := z.pitch u.B
  let y := (z₁.pitch u.B).v
  u.pre r lo hi && ready u v r lo hi z && ready u v₁ r lo hi z₁ &&
    decide (z.size=z₁.size ∧ z.span=z₁.span ∧ z.front.d=z₁.front.d ∧ z.front.v=z₁.front.v ∧ y ≤ d.v) &&
    (allN z.size fun k => decide (crossesAt T z z₁ k)) && d.good q u.step u.num &&
    costCheck lo (r.al*u.A) (r.bl*u.B) (charge d q T y u.step u.num) (wall q)

theorem ready_arms (hl : lo ≤ h) (hh : h ≤ hi)
    (hx : planeX F = r.x) (hy : planeY F = r.y) (hc : Covered r (planeA F) (planeB F))
    (hbig : (u.tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ))
    (hr : ready u v r lo hi z = true) :
    z.paidFor u.B ∧ ∀ k < z.size, Arm r (z.duo k) u.A u.B lo hi h F Γ (z.part k) := by
  obtain ⟨pre,hok⟩ := Bool.and_eq_true_iff.mp hr
  obtain ⟨hn,hspan,htot,hcenter,hspeed,hpad⟩ := of_decide_eq_true hok
  have check (k : ℕ) (hk : k < z.size) : (v k).pre r lo hi = true ∧ Fan.stepOK u (v k) r lo hi z k := by
    obtain ⟨hp,hstep⟩ := Bool.and_eq_true_iff.mp (allN_eq.mp pre k hk)
    exact ⟨hp,of_decide_eq_true hstep⟩
  have pd : z.paidFor u.B := by
    refine ⟨⟨hn,hspan,htot,?_⟩,hcenter,hspeed,hpad⟩
    exact fun k hk => (check k hk).2.2.2.2.2
  let q := tray F u.A u.B
  have arms (k : ℕ) (hk : k < z.size) : Arm r (z.duo k) u.A u.B lo hi h F Γ (z.part k) := by
    obtain ⟨hp,ha₀,hb₀,hμ,hlink,_⟩ := check k hk
    obtain ⟨_,_,_,_,_,_,_,_,coh₂⟩ := coherent hp
    obtain ⟨fit₂,_⟩ := coh₂ _ _ _ hc hl hh
    have eq' : q = (v k).box r (planeA F) (planeB F) := by simp only [q,Cue.box,tray,hx,hy,ha₀,hb₀]
    have fit₂' : Fits ((v k).tangent lo hi) q h := by rw [eq'];exact fit₂
    have hbig₂ : ((v k).tangent lo hi).μ*p7000*planeB F < (Γ.card:ℚ) := by
      simp only [Cue.tangent,hμ]
      exact hbig
    exact ⟨v k,fit₂',hbig₂,eq',hb₀,hlink⟩
  exact ⟨pd,arms⟩

theorem regular (tp : TrimPrice) (sp : SupplyPrice7101) (pk : Site g s t h)
    (ht : Γ ⊆ t) (hl : lo ≤ h) (hh : h ≤ hi)
    (l : PlaneLaw P F 1) (gr : InGraph P F H)
    (p : Law F (jetH H) (topH H) (botH H) G)
    (hx : planeX F = r.x) (hy : planeY F = r.y)
    (hc : Covered r (planeA F) (planeB F)) (hs : ∀ z ∈ Γ, Regular F (jetH H) (botH H) (point g s z))
    (ok : pass u v v₁ r lo hi T z z₁ = true) (he : Coherent u r lo hi) :
    (Γ.card:ℚ) ≤ (u.tangent lo hi).μ*p7000*planeB F := by
  by_contra! hbig
  obtain ⟨h₀,h₁,hy₀,hxy,h₂,h₃,hA,hB,coh⟩ := he
  obtain ⟨fit,ha',_⟩ := coh _ _ _ hc hl hh
  simp only [pass,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨⟨_,hr⟩,hr'⟩,heq⟩,hx'⟩,hgood⟩,hcost⟩ := ok
  obtain ⟨hsz,hsp,hde,hve,hle⟩ := of_decide_eq_true heq
  obtain ⟨pd,arms⟩ := ready_arms hl hh hx hy hc hbig hr
  obtain ⟨pd',arms'⟩ := ready_arms hl hh hx hy hc hbig hr'
  let q := tray F u.A u.B
  let d := z.pitch u.B
  have ha := h₂.trans_le hc.1
  have hb := h₃.trans_le hc.2.2.1
  have eq : q = u.box r (planeA F) (planeB F) := by simp only [q,Cue.box,tray,hx,hy]
  have hg : d.good q u.step u.num = true := eq.symm ▸
    (show d.good (u.box r (planeA F) (planeB F)) u.step u.num = true from hgood)
  have hv : costCheck lo (r.al*u.A) (r.bl*u.B) (charge d q T (z₁.pitch u.B).v u.step u.num) (wall q) = true := by
    rw [eq];exact hcost
  have hl' := h₀.trans hl
  have hh' := hh.trans h₁
  have fit' : Fits (u.tangent lo hi) q h := by rw [eq];exact fit
  have hw := layer_lower (q:=q) sp pk hl' hh' (Nat.mul_pos ha hA) ha' (Nat.mul_pos hb hB) fit.second
  have cross := crossing pd.1 hsz hsp
    (fun k hk => of_decide_eq_true (allN_eq.mp hx' k hk)) hb
  have he := under (V:=liftSpace g s t h (planeA F*u.A) (planeB F*u.B)) l
    (by omega : 0 < lo) hl (by omega) (Nat.mul_pos h₂ hA) (Nat.mul_pos h₃ hB)
    (Nat.mul_le_mul_right u.A hc.1) (Nat.mul_le_mul_right u.B hc.2.2.1)
    ha hb hB pd' cross hle pd hg hv (fun _ => fit'.layers_le)
    (fun n i _ => exclude tp pk hl' hh' ht l gr p hs hy₀ hxy pd.1 arms pd'.1 arms' hde hve n i)
    (horizon (h+19))
  exact he.not_ge hw
theorem valid (tp : TrimPrice) (bp : BadPrice) (sp : SupplyPrice7101)
    (ok : pass u v v₁ r lo hi T z z₁ = true) : r.validHill lo hi := by
  intro P F H g s t Γ h N pk hl hh ht hz l gr light hx hy ha ha' hb hb' _ _ hn _ _
  have hpre := ok
  simp only [pass,Bool.and_eq_true] at hpre
  have he := coherent hpre.1.1.1.1.1.1
  have hc : Covered r (planeA F) (planeB F) := ⟨ha,ha',hb,hb'⟩
  obtain ⟨G,p⟩ := make_law l gr (he.2.2.1.trans_eq hy.symm)
  let test (z : K) : Prop := Regular F (jetH H) (botH H) (point g s z)
  let reg := Γ.filter test
  let bad := Γ.filter fun z => ¬test z
  have hr : reg ⊆ Γ := Finset.filter_subset ..
  have hb₁ : bad ⊆ Γ := Finset.filter_subset ..
  have hh₀ := regular tp sp pk (hr.trans ht) hl hh l gr p hx hy hc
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

end Iris71.Geo.Radial.Hill.Mosaic.Hinge
end
end Twice
