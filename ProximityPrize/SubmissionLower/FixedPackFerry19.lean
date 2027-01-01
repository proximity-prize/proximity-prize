import ProximityPrize.SubmissionLower.FixedHigh19
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 5000000
set_option maxRecDepth 34000
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false
noncomputable section
namespace Aster71.Layers
open Tests Finset Tests.Fleet19
namespace Ferry19
open Rush19
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infix:50 " ≤ₙ " => Nat.ble
variable {G : ShiftBill19} {V E : Extent19} {p : Glide19} {l j g B U : ℕ}
  {R S : LinearBill19} {A : Anchor19} {Gr : RearGrid19}
  {F : RearPlan19} {wide : Bool} {mode flag a : ℕ}
def unit (G : ShiftBill19) (V : Extent19) (p : Glide19) (l : ℕ) (R : LinearBill19) (j g : ℕ) :=
 let n := count R j g V.b0 V.u0
 let d := 720000000000000 *ₙ n
 let c := m p.v j g p.s G.r G.w
 let z := m p.v j g p.s 144503 63003 +ₙ (p.base +ₙ p.grad *ₙ n)
 let h := h p.v j g p.s
 let N := 144500 /ₙ (G.r +ₙ V.b0) +ₙ 1
 let a := naa8 *ₙ count G.fee j g V.b1 V.u1 -ₙ G.tax *ₙ (n *ₙ naa8 +ₙ 1)
 let k := m p.v j g p.s V.b0 V.u0
 let L := m p.v j g p.s V.b1 V.u1
 (1 ≤ₙ n) && (1 ≤ₙ a) && chord h k c z d p.f N (a +ₙ k *ₙ l -ₙ L *ₙ l) l


theorem spread {h k c z d f N a L t : ℕ}
    (hd : chord h k c z d f N (a+k*t-L*t) t = true) (M : ℕ) :
    Chord19 h k c z ((d:ℚ)/f) N M L a t := by
  have hu := Rush19.chord.sound hd
  have hv := hu.2.2.2.2.1
  have hi : (a+k*t-L*t:ℕ)+L*t ≤ a+k*t := by omega
  have hh := hu.sound M
  obtain ⟨x,hb,hx⟩ := hh.bound
  refine ⟨hh.pos,hh.fee,x,hb,?_⟩
  have ho : ((a+k*t-L*t:ℕ):ℚ)+L*(t:ℚ) ≤ a+k*(t:ℚ) := by exact_mod_cast hi
  linarith only [hx,ho]

theorem move {h k c z d κ σ t k' σ' : ℚ} {N M : ℕ}
    (hc : Chord19 h k c z d N M κ σ t) (hk : k ≤ k') (ha : k' ≤ κ) (hs : σ ≤ σ') :
    Chord19 h k' c z d N M k' σ' t := by
  obtain ⟨a,hb,ha'⟩ := hc.bound
  refine ⟨hc.pos,hc.fee,a,⟨hb.1,?_⟩,?_⟩
  · intro e he hm
    refine le_trans ?_ (hb.2 e he hm)
    unfold bill
    refine sum_le_sum fun i hi => ?_
    unfold row
    refine sum_le_sum fun j hj => ?_
    unfold cell scaled
    exact div_le_div_of_nonneg_right
      (cube_mono (sub_le_sub (sub_le_sub (sub_le_sub le_rfl
        (mul_le_mul_of_nonneg_left hk (Nat.cast_nonneg _))) le_rfl) le_rfl)) (by positivity)
  · exact lt_of_le_of_lt (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right ha (nonneg_of_mul_nonneg_right hb.1 hc.fee))) (ha'.trans_le hs)

theorem unit.sound (hn : unit G V p l R j g = true) (hs : 33*p.v ≤ p.s) :
    let n := R.eval j g V.b0 V.u0
    0 < (n:ℚ) ∧
    Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s V.b0 V.u0)
      (nad6 p.v j g p.s G.r G.w)
      (nad6 p.v j g p.s 144503 63003 + ShiftBill19.line p.base p.grad n)
      ((720/p.f)*n) (144500/(G.r+V.b0)+1) V.b1 (nad6 p.v j g p.s V.b1 V.u1)
      (G.net j g V.b1 V.u1 n) l := by
  simp only [unit,Bool.and_eq_true,Nat.ble_eq] at hn
  obtain ⟨⟨hn,ha⟩,hd⟩ := hn
  obtain ⟨hp,hr,hz,hy,hh⟩ := Rush19.scaled (count.eval R j g V.b0 V.u0) hn
  let x := G.fee.eval j g V.b1 V.u1
  let y := G.tax * (count R j g V.b0 V.u0 * naa8 + 1)
  have hf : x.toNat = naa8 * count G.fee j g V.b1 V.u1 := count.eval ..
  have haa : 1 ≤ naa8 * count G.fee j g V.b1 V.u1 - y := ha
  have hq : (G.tax:ℤ) * (R.eval j g V.b0 V.u0+1) = y := by
    dsimp only [y]; rw [hh]; push_cast; rfl
  have hnn : 0 ≤ x-y := by omega
  have hi : (x-y).toNat = naa8 * count G.fee j g V.b1 V.u1 - y := by omega
  let n := R.eval j g V.b0 V.u0
  have hc : Chord19 ((netH18 p.v j g p.s:ℕ):ℚ) (netM18 p.v j g p.s V.b0 V.u0)
      (netM18 p.v j g p.s G.r G.w)
      ((netM18 p.v j g p.s 144503 63003 + (p.base + p.grad*(n.toNat/naa8)):ℕ):ℚ)
      (((720*n.toNat:ℕ):ℚ)/p.f) (144500/(G.r+V.b0)+1) V.b1
      (netM18 p.v j g p.s V.b1 V.u1) (x-y).toNat l := by
    dsimp only [n]; rw [hi,hy,hz]
    exact spread hd V.b1
  rw [ShiftBill19.of_nat hnn,naX1 hs,nag6 hs,nag6 hs,
      nag6 hs] at hc
  have he : ((n.toNat/naa8:ℕ):ℚ) = (n:ℚ)/naa8 := by
    rw [eq_div_iff (show (naa8:ℚ) ≠ 0 by norm_num [naa8]),←Nat.cast_mul,hr,ShiftBill19.of_nat hp.le]
  refine ⟨Int.cast_pos.mpr hp,?_⟩
  unfold ShiftBill19.net ShiftBill19.line
  dsimp only [n] at he
  dsimp only [n] at hc
  rw [←hq] at hc
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, he, ShiftBill19.of_nat hp.le,Int.cast_sub,
    Int.cast_mul,Int.cast_natCast,Int.cast_add,Int.cast_one,nag6 hs] at hc
  rw [div_mul_eq_mul_div]
  exact hc

def fitted (G : ShiftBill19) (R : LinearBill19) : Prop :=
  R.x = 0 ∧ R.y = 0 ∧ G.fee.x ≤ 0 ∧ G.fee.y ≤ 0
instance : Decidable (fitted G R) := by unfold fitted; infer_instance

theorem reach (hfit : fitted G R) (h : unit G V p l R j g = true)
    (hv : V.has B U) (hs : 33*p.v ≤ p.s) : G.Node V p l j g B U (R.eval j g B U) := by
  obtain ⟨hx,hy,hb,hu⟩ := hfit
  obtain ⟨hl,hr,hl',hr'⟩ := hv
  obtain ⟨hn,hc⟩ := unit.sound h hs
  have hn' : R.eval j g V.b0 V.u0 = R.eval j g B U := by
    simp only [LinearBill19.eval,hx,hy,zero_mul]
  rw [hn'] at hn hc
  refine ⟨hn,move hc (nad6.grow hs le_rfl le_rfl hl hl')
     (nad6.grow hs le_rfl le_rfl hr hr') ?_⟩
  unfold ShiftBill19.net
  refine sub_le_sub (Int.cast_le.mpr ?_) le_rfl
  unfold LinearBill19.eval
  refine mul_le_mul_of_nonneg_left ?_ (Int.natCast_nonneg _)
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonpos_left (by exact_mod_cast hr) hb))
    (mul_le_mul_of_nonpos_left (by exact_mod_cast hr') hu)

def survey (G : ShiftBill19) (E V : Extent19) (p : Glide19) (l : ℕ) (R : LinearBill19) :=
 decide (fitted G R) && rect E fun j g =>
  unit G V p l R j g || rect V (FastMany19.corner G V p l R j g)

theorem survey.sound (hc : survey G E V p l R = true) (he : E.has j g)
    (hv : V.has B U) (hs : 33*p.v ≤ p.s) : G.Node V p l j g B U (R.eval j g B U) := by
  obtain ⟨hf,hw⟩ := Bool.and_eq_true_iff.mp hc
  have aux : OnePlan19.vertices E (fun j g => G.Node V p l j g B U (R.eval j g B U)) := by
    apply rect.sound _ hw
    intro x y hxy
    rcases Bool.or_eq_true_iff.mp hxy with h|h
    · exact reach (of_decide_eq_true hf) h hv hs
    have hd : OnePlan19.vertices V (fun B U => G.Node V p l x y B U (R.eval x y B U)) :=
      rect.sound (fun _ _ h => (FastMany19.corner.sound h).sound hs) h
    exact hd.all (fun ha hb => ShiftBill19.Node.other ha hb) hv
  exact aux.all (fun ha hb => ShiftBill19.Node.axis ha hb) he


open ShiftBill19
variable {r w : ℕ} {m : ℚ} {see : Bool}
def broad (G : ShiftBill19) (E V : Extent19) (p : Glide19) (R S : LinearBill19) : Prop :=
  let k := netM18 p.v E.b1 E.u1 p.s V.b1 V.u1
  let y := netM18 p.v E.b1 E.u1 p.s 144503 63003
  let a := max (144503*20*p.v) (63003*p.s)
  let q := p.s*p.v
  0 < p.v ∧ 33*p.v ≤ p.s ∧ 0 < p.f ∧ 0 < p.rate ∧ 0 < p.base ∧
    assures p.pivot p.base p.grad (p.rate*y*a) k p.f q ∧ p.last ≤ p.slope ∧
    survey G E V p p.slope R = true ∧ survey G E V p p.last S = true

theorem broad.sound (h : broad G E V p R S) (he : E.has j g) (hv' : V.has B U)
    (hmin : 0 < V.b0) (hb₀ : G.r ≤ r) (hu₀ : G.w ≤ w)
    (hlo : (R.eval j g B U:ℚ) ≤ m) (hhi : m ≤ (S.eval j g B U:ℚ))
    (hT : naL4 j g p.s p.v p.f p.rate wide see) :
    ∃ μ, μ + G.tax*m ≤ G.fee.eval j g B U ∧ nav1 wide see j g B U r w m μ := by
  let n := ⌊m⌋₊
  let l := R.eval j g B U
  let u := S.eval j g B U
  have hn' : m < (n:ℚ)+1 := Nat.lt_floor_add_one m
  have hd₁ := survey.sound h.2.2.2.2.2.2.2.1 he hv' h.2.1
  have hd₂ := survey.sound h.2.2.2.2.2.2.2.2 he hv' h.2.1
  have hnm : (n:ℚ) ≤ m := Nat.floor_le (hd₁.pos.le.trans hlo)
  have hlpos : 0 ≤ l := by exact_mod_cast hd₁.pos.le
  have hupos : 0 ≤ u := by exact_mod_cast hd₂.pos.le
  have hh₁ : (l.toNat:ℚ) ≤ m := (of_nat hlpos).le.trans hlo
  have hh₂ : (n:ℚ) ≤ (u.toNat:ℚ) := hnm.trans (hhi.trans_eq (of_nat hupos).symm)
  obtain ⟨x,y,hx,hy,hadd,hnc⟩ := na0H (Nat.le_floor hh₁) (Nat.cast_le.mp hh₂)
  rw [of_nat hlpos,of_nat hupos] at hnc
  have h₀ : Chord19 (naE2 p.v j g p.s) (nad6 p.v j g p.s B U)
      (nad6 p.v j g p.s G.r G.w)
      (nad6 p.v j g p.s 144503 63003 + line p.base p.grad n) ((720/p.f)*n)
      (144500/(G.r+V.b0)+1) V.b1 (nad6 p.v j g p.s B U) (G.net j g B U n)
      (x*p.slope+y*p.last) := by
    refine hd₁.chord.between hd₂.chord hx hy hadd ?_ ?_ ?_ ?_ (Nat.cast_le.mpr h.2.2.2.2.2.2.1)
    · unfold line
      rw [hnc]
      dsimp only [l,u]
      linear_combination -(nad6 p.v j g p.s 144503 63003 + p.base)*hadd
    · rw [hnc]
      dsimp only [l,u]
      ring
    · unfold net
      rw [hnc]
      dsimp only [l,u]
      linear_combination ((G.fee.eval j g B U:ℚ) - G.tax)*hadd
    exact mul_le_mul_of_nonneg_left (hlo.trans hhi) (by positivity)
  have hl := Nat.cast_pos (α:=ℚ) |>.mp (show (0:ℚ) < n from hd₁.pos.trans_le
    (by rw [←of_nat hlpos];exact Nat.cast_le.mpr (Nat.le_floor hh₁)))
  refine ⟨G.net j g B U n,?_,n,p.s,p.v,p.f,p.rate,line p.base p.grad n,hnm,hT,?_⟩
  · unfold net
    linarith only [mul_le_mul_of_nonneg_left hn'.le (Nat.cast_nonneg G.tax)]
  intro box l hg
  obtain ⟨hv,hs,hf,hr,her,hm,_⟩ := h
  obtain ⟨hb,hb',hw,hw'⟩ := hv'
  have hd : 144500/(r+B) ≤ 144500/(G.r+V.b0) :=
    Nat.div_le_div_left (Nat.add_le_add hb₀ hb) (by omega)
  have hc := h₀.forward (nad6.grow hs le_rfl le_rfl hb₀ hu₀) le_rfl
    (Nat.succ_le_succ hd) hb'
  let a := max (144503*20*p.v) (63003*p.s)
  let q := p.s*p.v
  have hq : 0 < q := Nat.mul_pos (by omega) hv
  have h₁ : 144503*20*q ≤ a*p.s := by
    dsimp [q,a]
    exact (show 144503*20*(p.s*p.v) = 144503*20*p.v*p.s by ring).le.trans
      (Nat.mul_le_mul_right _ (le_max_left _ _))
  have h₂ : 63003*q ≤ a*p.v := by
    rw [show 63003*q = 63003*p.s*p.v by unfold q; ring]
    exact Nat.mul_le_mul_right _ (le_max_right _ _)
  have h₃ := Nat.cast_pos (α:=ℚ) |>.mpr hg.pos
  have ha : 0 ≤ (a:ℚ)/q := by positivity
  refine ⟨hl,Nat.cast_pos.mpr hf,Nat.cast_pos.mpr hr,?_,?_,?_⟩
  · rw [hg.volume_eq]
    exact h₀.pos
  · have heps : (0:ℚ) < line p.base p.grad n := by unfold line;positivity
    refine ⟨heps,(a:ℚ)/q,ha,?_,?_,?_⟩
    · rw [div_mul_eq_mul_div,le_div_iff₀ h₃]
      have h₄ := mul_le_mul_of_nonneg_left (horizontalI hq h₁) h₃.le
      have h₅ := congrArg (fun x => ((a:ℚ)/q)*x) hg.hor
      linarith only [h₄,h₅]
    · rw [hg.vert,Nat.cast_mul l p.v,←mul_assoc,div_mul_cancel₀ _ h₃.ne']
      exact verticalI hq h₂
    rw [hg.mixed_eq,hg.mixed_eq,←nag6 hs,←nag6 hs]
    apply nbh9 hf hq
    have hg₁ := netM18.grow hs he.2.1 he.2.2.2 (le_refl 144503) (le_refl 63003)
    have hg₂ := netM18.grow hs he.2.1 he.2.2.2 hb' hw'
    have hv₁ := hm.sound n
    rw [Nat.cast_mul,Nat.cast_mul] at hv₁
    refine le_trans ?_ hv₁
    gcongr
  rw [hg.volume_eq,hg.mixed_eq,hg.mixed_eq,hg.mixed_eq]
  intro J
  exact hc.valid


open RearGrid19
def sheetQ (G : RearPlan19) (Gr : RearGrid19) (V E : Extent19) (mode flag : ℕ) (p : Glide19) (wide : Bool) : Prop :=
  accepts E mode p wide ∧ broad (G.office Gr V mode) E (Gr.crop V E mode) p
    (lower E flag) (upper E mode flag)

def signedQ (G : RearPlan19) (Gr : RearGrid19) (V E : Extent19) (mode a : ℕ) : Prop :=
  Gr.permits mode (a%8) E ∧
  sheetQ G Gr V E mode (a%8) (Glide19.strip E (Gr.crop V E mode) a false) false ∧
    (if (a >>> 3)%64 ≠ 0 then (Glide19.strip E (Gr.crop V E mode) a false).rate = 118023
      else sheetQ G Gr V E mode (a%8) (Glide19.strip E (Gr.crop V E mode) a true) true)

def flight (B : ShiftBill19) (E V : Extent19) (p : Glide19) (L M : LinearBill19) : Bool :=
  permit E V p && (p.last ≤ₙ p.slope) &&
  survey B E V p p.slope L && survey B E V p p.last M

theorem flight.sound (hc : flight G E V p R S = true) : broad G E V p R S := by
  simp only [flight,permit,Bool.and_eq_true,Nat.ble_eq,decide_eq_true_eq] at hc
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,h⟩,i⟩ := hc
  exact ⟨a,b,c,d,e,f,g,h,i⟩

def page (F : RearPlan19) (Gr : RearGrid19) (V E : Extent19) (mode flag : ℕ)
    (p : Glide19) (wide : Bool) : Bool :=
 FastMany19.chart E mode p wide && flight (F.office Gr V mode) E (Gr.crop V E mode) p
    (RearGrid19.lower E flag) (RearGrid19.upper E mode flag)

theorem page.sound (h : page F Gr V E mode flag p wide = true) :
    sheetQ F Gr V E mode flag p wide := by
  rw [page,Bool.and_eq_true] at h
  exact ⟨FastMany19.chart.sound h.1,flight.sound h.2⟩

def take (F : RearPlan19) (Gr : RearGrid19) (V E : Extent19) (mode a : ℕ) : Bool :=
  decide (Gr.permits mode (a%8) E) &&
  page F Gr V E mode (a%8) (Glide19.strip E (Gr.crop V E mode) a false) false &&
    (if (a >>> 3)%64 ≠ 0 then decide ((Glide19.strip E (Gr.crop V E mode) a false).rate = 118023)
      else page F Gr V E mode (a%8) (Glide19.strip E (Gr.crop V E mode) a true) true)

theorem take.sound (h : take F Gr V E mode a = true) : signedQ F Gr V E mode a := by
  simp only [take,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,page.sound h.1.2,?_⟩
  split
  · rename_i hx
    exact of_decide_eq_true (by simpa only [if_pos hx] using h.2)
  · rename_i hx
    exact page.sound (by simpa only [if_neg hx] using h.2)

def run (F : RearPlan19) (Gr : RearGrid19) (V E : Extent19) (mode : ℕ) : Grade19 → Bool
  | .skip => if mode=0 then decide (Gr.skip V E mode) else FastMany19.freeLow E
  | .pay a => atomN a fun n => take F Gr V E mode n
  | .fork top l r =>
    run F Gr V (E.chop top false) mode l && run F Gr V (E.chop top true) mode r


section
variable {G : RearPlan19} {R W : ℕ} {t : ℚ} {s : Grade19}
theorem signedQ.take (h : signedQ G Gr V E mode a) (wide : Bool) :
    ∃ p, sheetQ G Gr V E mode (a%8) p wide := by
  obtain ⟨_,h,f⟩ := h
  cases wide
  · exact ⟨_,h⟩
  split at f
  · refine ⟨Glide19.strip E (Gr.crop V E mode) a false,?_,h.2⟩
    rcases h.1 with ⟨hm,hf|hn⟩|hc
    · have := hf.1
      omega
    · exact .inl ⟨hm,.inr hn⟩
    exact .inr hc
  exact ⟨_,f⟩

theorem run.sound (h : run G Gr V E mode s = true)
    (hj : Gr.applies mode j g B U t) (he : E.has j g) (hv : V.has B U)
    (hv₀ : 0<V.b0) (hr : Gr.r ≤ R) (hw : Gr.w ≤ W) (wide : Bool) :
    G.atPoint (G.menu V mode) wide j g B U R W t := by
  induction s generalizing E with
  | skip =>
    exfalso
    apply hj.possible hv he
    rw [run] at h
    split at h
    · exact of_decide_eq_true h
    · rename_i hx
      rw [RearGrid19.skip,if_neg hx]
      exact FastMany19.freeLow.sound h
  | pay a =>
    rw [run,atomN_eq] at h
    have hs := take.sound h
    obtain ⟨p,h₀,h₁⟩ := hs.take wide
    have hp : 0 < (Gr.crop V E mode).b0 := by
      unfold RearGrid19.crop
      split <;> simp only [hv₀,lt_max_iff, true_or]
    obtain ⟨μ,hμ,hf⟩ := broad.sound h₁ he (hj.crop hv he) hp hr hw
      (hj.left he hs.1) (hj.right he _) (hj.ticket he h₀ h₁.2.1)
    exact ⟨μ,hμ,plain hf⟩
  | fork top l r hl hr' =>
    simp only [run,Bool.and_eq_true] at h
    rcases he.chop top with hh|hh
    · exact hl h.1 hh
    exact hr' h.2 hh


universe ν
theorem charge {A : Anchor19} {q p : Grade19}
    (hz : Gr.admits A) (hg : G.checkShape Gr V)
    (h₀ : ∀ B U, V.has B U → B+A.r ≤ 335 → U+A.w ≤ 145 → G.enough Gr V A B U)
    (h₁ : run G Gr V (Gr.region V 0) 0 s = true)
    (h₂ : run G Gr V (Gr.region V 1) 1 q = true)
    (h₃ : run G Gr V (Gr.region V 2) 2 p = true) : na9e.{ν} Gr.k A V := by
  intro α I H S b u m B U R W F h hv wide
  obtain ⟨_,_,hw,_⟩ := h.front
  have hr := hz.2.2.2.1.trans hw.small
  have hu := hz.2.2.2.2.trans hw.few
  have hd := h₀ B U hv ((Nat.add_le_add_left hw.small _).trans h.hB) ((Nat.add_le_add_left hw.few _).trans h.hU)
  refine RearPlan19.balance hg h hz hv hd ?_ ?_ ?_
  · intro i hi
    have hf := h.selection hz hi
    have ha : Gr.applies 0 (b i) (u i) B U (m i) := hf
    refine run.sound h₁ ha ?_ hv hg.1 hr hu wide
    have := hf.item.large
    have := hf.item.us
    have := hf.width
    have := hf.weight
    have := hv.2.1
    have := hv.2.2.2
    simp only [region,if_true,Extent19.has]
    omega
  · intro i hi
    obtain ⟨ha,hb,hc,hd,he⟩ := h.high i hi
    have hh : Gr.applies 2 (b i) (u i) B U (m i) := by
      simp only [applies,show ¬(2:ℕ)=0 by decide,show ¬(2:ℕ)=1 by decide,if_false]
      exact ⟨ha,hd,he⟩
    refine run.sound h₃ hh ?_ hv hg.1 hr hu wide
    have := ha.ux
    have := ha.extent.2.2.2
    norm_num [region,Extent19.has,naD1] at this ⊢
    omega
  · intro i hi
    have ha := h.extra i hi
    have hh : Gr.applies 1 (b i) (u i) B U (m i) := by
      simp only [applies,show ¬(1:ℕ)=0 by decide,if_false,if_true]
      exact ha
    exact run.sound h₂ hh ha.1.extent hv hg.1 hr hu wide


end
def audit (Gr : RearGrid19) (L : List Anchor19) (V : Extent19) (G : RearPlan19)
    (s q p : Grade19) :=
  decide (G.checkShape Gr V) && (L.all (FastMany19.span G Gr V)) &&
  run G Gr V (Gr.region V 0) 0 s &&
  run G Gr V (Gr.region V 1) 1 q &&
  run G Gr V (Gr.region V 2) 2 p

end Ferry19

namespace naa1
open Ferry19
universe ν
variable {Gr : RearGrid19} {L : List Anchor19} {V : Extent19}

theorem speedy (G : RearPlan19) (s q p : Grade19)
    (hg : Ferry19.audit Gr L (Gr.tighten V) G s q p = true) : naa1.{ν} Gr L V := by
  intro A ha hz α I H S b u m B U R W F h hv
  simp only [Ferry19.audit,FastMany19.span.eq,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hg
  obtain ⟨⟨⟨⟨hc,hf⟩,hm⟩,hs⟩,hh⟩ := hg
  refine Ferry19.charge hz hc ?_ hm hs hh h (h.tighten hz hv)
  intro B U hv
  exact RearPlan19.checkRange.sound (hf A ha) hc hv

end naa1
end Aster71.Layers
end
