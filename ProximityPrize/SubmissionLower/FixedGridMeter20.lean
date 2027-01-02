import ProximityPrize.SubmissionLower.FixedGuardMeter20
set_option autoImplicit false
set_option linter.all false
set_option maxHeartbeats 6000000
set_option maxRecDepth 32000
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace aaa.aeP
open aaq Finset gXp gXe gUy gwU aaq.gT8 gUu
namespace pra

local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def unitCost (E : giA) (i j g : ℕ) :=
 bif i =ₙ 1 then 114 *ₙ j +ₙ 979 *ₙ g else
 bif i =ₙ 2 then 20 *ₙ j +ₙ 1400 *ₙ g else gw5 E.b0 E.u0
def coin0 (G : gXe) (A : gjB) (p : gUx) (V : giA) (E : giA) (i : ℕ)
    (l j g : ℕ) : Bool :=
 let n := unitCost E i j g
 let k := m p.v j g p.s V.b0 V.u0
 let c := m p.v j g p.s A.r A.w
 let y := m p.v j g p.s 144503 63003
 let h := h p.v j g p.s
 let a := gjc G.s G.t j g
 let x := m p.v j g p.s V.b1 V.u1
 let z := y +ₙ (p.base +ₙ p.aIb *ₙ (n))
 (1 ≤ₙ n) &&
 (x *ₙ l ≤ₙ a +ₙ k *ₙ l) &&
 bGl h k c z (720000000000000 *ₙ n) p.f (144500 /ₙ (A.r +ₙ V.b0) +ₙ 1)
  (a +ₙ k *ₙ l -ₙ x *ₙ l) l
def cap0 (G : gXe) (A : gjB) (p : gUx) (V : giA) (E : giA) (i : ℕ)
    (j g : ℕ) : ℕ :=
 let n := unitCost E i j g
 let k := m p.v j g p.s V.b0 V.u0
 let c := m p.v j g p.s A.r A.w
 let y := m p.v j g p.s 144503 63003
 let h := h p.v j g p.s
 let a := gjc G.s G.t j g
 let x := m p.v j g p.s V.b1 V.u1
 let z := y +ₙ (p.base +ₙ p.aIb *ₙ (n))
 let b := base h k c z (720000000000000 *ₙ n) p.f (144500 /ₙ (A.r +ₙ V.b0) +ₙ 1)
 (a -ₙ (b +ₙ 2)) /ₙ x
def least (a b : ℕ) (f : ℕ → ℕ) : ℕ := bif a =ₙ b then f a else aLs (f a) (f b)
def af6 (E : giA) (f : ℕ → ℕ → ℕ) : ℕ :=
 least E.b0 E.b1 fun j => least E.u0 E.u1 fun g => f j g
def small0 (G : gXe) (A : gjB) (V E : giA) (p : gUx) (i : ℕ) :=
  bmB E V p && decide (gw2 p E) && decide (gXA E i) &&
  let l := af6 E (cap0 G A p V E i)
  fuK E (coin0 G A p V E i l)
def minor (G : gXe) (A : gjB) (V E : giA) : gwS → Bool
 | .skip => gT1 E
 | .pay z => gUd z fun z => small0 G A V E (buck E V z) (z %ₙ 8)
 | .fork u l r => minor G A V (E.giS u false) l && minor G A V (E.giS u true) r
variable {G : gXe} {A : gjB} {V E : giA} {p : gUx}
    {H : gXd} {s l r : gwS} {i z : ℕ} {pay : Bool}

theorem unitCost.eq (E : giA) (i j g B U : ℕ) :
    unitCost E i j g = count (gXe.flat E i) j g B U := by
  rw [count.eq]
  by_cases h : i = 1
  · subst i
    simp [gXe.flat, unitCost]
    rfl
  have hh : (i =ₙ 1) = false := Bool.eq_false_iff.mpr (fun e => h (Nat.beq_eq.mp e))
  by_cases h' : i = 2
  · subst i
    simp [gXe.flat, unitCost]
    rfl
  have hh' : (i =ₙ 2) = false := Bool.eq_false_iff.mpr (fun e => h' (Nat.beq_eq.mp e))
  simp [unitCost,gXe.flat,h,h',hh,hh']

theorem small0.sound (hc : small0 G A V E p i = true) :
    G.small A V E {p with slope := af6 E (cap0 G A p V E i)} i := by
  apply gUu.low.sound
  have hi (l j g : ℕ) : coin0 G A p V E i l j g =
      gUu.coin G A {p with slope := l} V (gXe.flat E i) j g := by
    unfold coin0
    rw [unitCost.eq _ _ _ _ V.b0 V.u0]
    rfl
  have hh (l : ℕ) : coin0 G A p V E i l =
      gUu.coin G A {p with slope := l} V (gXe.flat E i) := funext fun j => funext (hi l j)
  simp only [small0,hh] at hc
  exact hc
theorem minor.sound {j g B U R W : ℕ} {t : ℚ} (h : minor G A V E s = true)
    (hp : Frugal19 j g t) (hv : V.has B U) (he : E.has j g)
    (hz : G.valid A V) (hr : A.r ≤ R) (hw : A.w ≤ W) (wide : Bool) :
    giE wide j g B U R W t (G.gXi j g) := by
  induction s generalizing E with
  | skip =>
    exact (hp.gT0 he (gT1.sound h)).elim
  | pay a =>
    simp only [minor,gUe] at h
    exact (small0.sound h).sound hp he hv hz.1 hr hw wide
  | fork u _ _ hl hr' =>
    simp only [minor,Bool.and_eq_true] at h
    rcases he.giS u with hx|hx
    · exact hl h.1 hx
    exact hr' h.2 hx

def ov0 (E V : giA) (s v f o i : ℕ) :=
 let p := Nat.shiftLeft (Nat.shiftRight i 6 %ₙ 512) (i %ₙ 64)
 let h := 2 *ₙ p *ₙ (s *ₙ v *ₙ 6 *ₙ f *ₙ f)
 let a := o *ₙ m v E.b1 E.u1 s 144503 63003 *ₙ top (2890060 *ₙ v) (63003 *ₙ s)
 let k := m v E.b1 E.u1 s V.b1 V.u1
 let c := bif i ≤ₙ 32767 then 4320 else 8640
 let t := bif i ≤ₙ 32767 then 3 else 1
 let q := s *ₙ v *ₙ 6 *ₙ f *ₙ f
 (⟨s,v,f,o,0,0,p,round (p *ₙ p *ₙ q +ₙ a *ₙ (c +ₙ t *ₙ k *ₙ f)) h,
  round (a *ₙ c *ₙ 1000000000000) h⟩ : gUx)
def kRL (E V : giA) (code i : ℕ) (wide : Bool) :=
 let u := 2 *ₙ E.u1 -ₙ 5
 bif code =ₙ 0 then
   bif wide then ov0 E V 5440 117 5821000000 354069 i
   else ov0 E V 7320 185 2370000000 354069 i
 else bif code ≤ₙ 16 then
  let d := Nat.shiftRight 6001399688063690529 (8 *ₙ ((code -ₙ 1) %ₙ 8)) %ₙ 256
  let f := bif code ≤ₙ 8 then 7766500000 else 13929428529
  ov0 E V (top (40 *ₙ (E.b1 -ₙ 1)) (u *ₙ d)) u f 118023 i
 else
  let v := bif code ≤ₙ 24 then 76 else bif code ≤ₙ 32 then 84 else
   bif code ≤ₙ 40 then top 95 u else bif code ≤ₙ 48 then top 97 (u +ₙ 1) else
   Nat.shiftRight 864381328606851673174 (7 *ₙ (code -ₙ 49)) %ₙ 128
  let y := (code -ₙ 17) %ₙ 8
  let s := bif (y =ₙ 0) || (49 ≤ₙ code) then top 188 (top (round (33 *ₙ v) 20) (2 *ₙ (E.b1 -ₙ 1)))
   else Nat.shiftRight 3927152693629686491136 (9 *ₙ y) %ₙ 512
  ov0 E V (20 *ₙ s) v (gUx.aas s v) 118023 i
def dSR (G : gXe) (A : gjB) (H : gXd) (E V : giA) (z code c : ℕ) (wide : Bool) :=
 let p := kRL E V code (Nat.shiftRight c 8) wide
 let i := z %ₙ 8
 let a := basis p A E V (G.low A H E i) (c %ₙ 16) 0
 let b := basis p A E V (G.high A H E i) (Nat.shiftRight c 4 %ₙ 16) 0
 {p with slope := gUx.value (flt (top a b)), last := gUx.value (flt b)}

def dcl (G : gXe) (A : gjB) (H : gXd) (E V : giA)
    (i : ℕ) (p : gUx) (wide : Bool) :=
  decide (p.primary E wide) && boxLoop (gUu.head G A V) E V p (G.low A H E i) (G.high A H E i)

def pair20 (G : gXe) (A : gjB) (H : gXd) (V E : giA) (z : ℕ) :=
 let F := (width H).aEe E V
 let i := z %ₙ 8
 let code := Nat.shiftRight z 3 %ₙ 64
 let p := dSR G A H E F z code (Nat.shiftRight z 9 %ₙ 16777216) false
 decide (gXA E (i%4)) && decide ((G.low A H E i).ordered (G.high A H E i) E F) &&
 dcl G A H E F i p false &&
 (if code = 0 then dcl G A H E F i (dSR G A H E F z code (Nat.shiftRight z 33) true) true
  else p.rate =ₙ 118023)
 
theorem pair20.take (h : pair20 G A H V E z = true) (wide : Bool) :
    let F := (width H).aEe E V
    let i := z % 8
    gXA E (i%4) ∧ (G.low A H E i).ordered (G.high A H E i) E F ∧
    ∃ p : gUx, p.primary E wide ∧
      (G.prime A F).g69 E F p (G.low A H E i) (G.high A H E i) := by
  have give (p : gUx) (F : giA) (i) (w) (h₁ : dcl G A H E F i p w = true) :
      p.primary E w ∧ (G.prime A F).g69 E F p (G.low A H E i) (G.high A H E i) := by
    simp only [dcl,Bool.and_eq_true,decide_eq_true_eq,gUu.head.eq] at h₁
    exact ⟨h₁.1,boxLoop.sound h₁.2⟩
  simp only [pair20,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ha,hb⟩,hc⟩,hd⟩ := h
  refine ⟨ha,hb,?_⟩
  have hp := give _ _ _ _ hc
  cases wide
  · exact ⟨_,hp⟩
  split at hd
  · exact ⟨_,give _ _ _ _ hd⟩
  refine ⟨_,?_,hp.2⟩
  rcases hp.1 with hf|other
  · have hu := hf.1
    rw [Nat.beq_eq.mp hd] at hu
    cases hu
  exact .inr other
def read : ℕ → ℕ → gwS × ℕ
 | 0, _ => (.skip,0)
 | d+1, n =>
   gUd n fun n =>
   let tag := n %ₙ 4
   let adu := Nat.shiftRight n 2
   bif tag =ₙ 0 then (.skip,adu)
   else bif tag =ₙ 3 then
     (.pay (g77 0 adu),Nat.shiftRight adu (steps 0 adu))
   else
     let l := read d adu
     let r := read d l.2
     (.fork (tag =ₙ 2) l.1 r.1,r.2)
def dLS (G : gXe) (A : gjB) (H : gXd) (V E : giA)
    (pay : Bool) : gwS → Bool
 | .skip => !decide (G.eligible A H V E)
 | .pay a => pay && gUd a (pair20 G A H V E)
 | .fork u l r => dLS G A H V (E.giS u false) pay l && dLS G A H V (E.giS u true) pay r

variable {j g B U R W : ℕ} {t e z : ℚ}
theorem dLS.sound {s : gwS} (h : dLS G A H V E pay s = true)
    (hp : G.gXy A H j g B U t e z) (hv : V.has B U) (he : E.has j g)
    (hz : G.valid A V) (hr : A.r ≤ R) (hw : A.w ≤ W) :
    pay = true ∧ ∀ wide, G.gXx A j g B U R W t e z wide := by
  induction s generalizing E with
  | skip =>
    have h' := hp.eligible hv he
    simp [dLS,h'] at h
  | pay a =>
    simp only [dLS,gUe,Bool.and_eq_true] at h
    have hV := hp.aEe hv he
    have hx : 0 < ((width H).aEe E V).b0 := hz.1.trans_le (le_max_left _ _)
    have hy : 0 < ((width H).aEe E V).u0 := hz.2.1.trans_le (le_max_left _ _)
    refine ⟨h.1,fun wide => ?_⟩
    obtain ⟨h1,h2,p₀,hq⟩ := pair20.take h.2 wide
    have hm := hp.edge (i:=a%8) he h1
    have hm' := h2.sound he hV
    have ht := hq.1.ticket he (hp.first.bho.upper hp.first.us hp.first.ux) hq.2.2.1
    obtain ⟨μ,hμ,hpaid⟩ := hq.2.sound he hV hx hr hw (le_min hm.1 hm') (min_le_right ..)
       (see:=false) (.inl ht)
    refine ⟨_,μ,hV,hx,hy,(hpaid.raise (min_le_left ..)).simple,?_⟩
    have hn := le_min (show ((G.bm1 A).eval j g B U:ℚ)+e-z ≤ t from by linarith only [hp.total]) hm.2
    exact le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn (Nat.cast_nonneg _))) hμ
  | fork u _ _ hl hr' =>
    simp only [dLS,Bool.and_eq_true] at h
    rcases he.giS u with hx|hx
    · exact hl h.1 hx
    exact hr' h.2 hx

def integral (G : gXe) (F : gjB) (H : gXd) (V E : giA)
    (pay : Bool) (s l r : gwS) :=
  decide (G.valid F V) && dLS G F H V E pay s &&
    (if pay then minor G F V gwW l &&
       (if H.u=0 then decide (G.k=0) else g8c G F H V (whole H) r) else true)

theorem integral.sound (h : integral G A H V E pay s l r = true) : G.valid A V ∧ dLS G A H V E pay s = true ∧
    (pay=true → minor G A V gwW l = true ∧
      (if H.u=0 then G.k=0 else G.g6S A H V (whole H) r = true)) := by
  simp only [integral,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro hp
  have hc := h.2
  rw [if_pos hp, Bool.and_eq_true] at hc
  refine ⟨hc.1,?_⟩
  split
  · rename_i hx
    simpa only [if_pos hx,decide_eq_true_eq] using hc.2
  · rename_i hx
    exact g8c.sound (by simpa only [if_neg hx] using hc.2)

end pra
namespace gXe
variable {α : Type*} {j g : ℕ} {t : ℚ} {G : gXe}
    {V E : giA} {A F : gjB} {H : gXd} {D K S : Finset α}
    {b u : α → ℕ} {m : α → ℚ} {see : α → Bool}
    {wide pay : Bool} {s l r : gwS}

theorem g6T.tRI (hv : pra.integral G F H V E pay s l r = true) (hpool : G.g6W A F)
    (h : gi5 j g t D K S b u m see) (hf : A.covers wide D K b u m see)
    (hh : gXf H K b u m) (he : E.has j g)
    (hV : V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)) :
    gjj wide j g t D K S b u m see := by
  have hv := pra.integral.sound hv
  obtain ⟨ξ,e,ha,hξ,hξ'⟩ := hf
  let B := j+(∑i∈K,b i)+∑i∈S,b i
  let U := g+(∑i∈K,u i)+∑i∈S,u i
  have hj : j≤B := by unfold B;omega
  have hg : g≤U := by unfold U;omega
  obtain ⟨v,h₀,h₁,ad3,hpay⟩ := hpool.apply ha hV hv.1 h.hB h.hU hj hg
    (g-j+(∑i∈K, (u i-b i))+(∑i∈S, (u i-b i))+(∑i∈D, (u i-b i)))
  have hr := hpool.1.trans ha.small
  have hw := hpool.2.1.trans ha.few
  have hq := g6V fun i hi => (h.extra i hi).2
  have ⟨hk,hk'⟩ := gXD fun i hi => (h.second i hi).1
  have ⟨hs,hs'⟩ := gXD fun i hi => (h.extra i hi).1
  have hD := h.hD
  obtain ⟨hu,hleft,hright⟩ := hh.total
  have hd : j+(H.u+2)/3 ≤ B := by unfold B;omega
  have hw₁ : g+H.u ≤ U := by unfold U;omega
  have hp : G.gXy F H j g B U t v (aaE K b u m) := by
    refine ⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;omega,h₁,h₀,hleft,hright,?_⟩
    have hp := hpay.trans h.mass
    rw [show B-j = (∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
        show U-g = (∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,g6U] at hp
    unfold aaE
    linarith only [hp,hq]
  obtain ⟨hy,bpa⟩ := pra.dLS.sound hv.2.1 hp hV he hv.1 hr hw
  obtain ⟨W,hμ,hV',hz,hz',hhotGlide,hcharge⟩ := bpa wide
  obtain ⟨ha₀,ha₁⟩ := hv.2.2 hy
  obtain ⟨η,hη,hη'⟩ := hh.g6R h.second hV hv.1 hr hw ha₁ wide
  have hminor (i) (hi : i∈S) := pra.minor.sound ha₀ (h.extra i hi).1 hV
    (h.extra i hi).1.extent hv.1 hr hw wide
  refine ⟨hμ,η,fun i => G.gXi (b i) (u i),ξ,?_,hhotGlide,hη',hminor,hξ'⟩
  rw [g6X]
  have hh' := hξ.trans ad3
  have hη₀ := le_sub_iff_add_le.mpr hη
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
  exact balance (j:=j) (g:=g) (B:=∑ i∈K,b i) (U:=∑ i∈K,u i)
    (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge

end gXe
namespace gXp
def gkK (H : gXd) (L : g60) (Fx : gXk) : gXp → Bool
  | .stop => L.all fun p => gUu.off Fx H p.1
  | .ticket Fy G F p l r =>
      pra.integral G F H Fy.V Fy.E (l != 0) (pra.read 20 p).1 (gUu.peel 20 l).1 (gUu.grade G F H Fy 2 r) &&
      L.all fun x => gUu.allowed Fx Fy H G F x.1
  | .fork n docL docR => gkK H L (Fx.left n) docL && gkK H L (Fx.right n) docR
  | .divide n docL docR => gkK H (yes L n) Fx docL && gkK H (no L n) Fx docR

universe v
variable {H : gXd} {L : g60} {Fx : gXk} {R : gXp}
theorem gkK.sound (hc : gkK H L Fx R = true) : rules.{v} H L Fx := by
  induction R generalizing L Fx with
  | stop =>
    intro α j g docR D K S b u m see wide A k hk h hf hh hx
    simp only [gkK,List.all_eq_true,decide_eq_true_eq] at hc
    exact (((gXk.real h hf hh).akE hx).1 (gUu.off.sound (hc _ hk))).elim
  | ticket Fy G F p l r =>
    intro α j g docR D K S b u m see wide A k hk h hf hh hx
    simp only [gkK,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
    have ha := (gXk.real h hf hh).akE hx
    have hb := (gUu.allowed.sound (hc.2 _ hk)).resolve_left ha.1
    have hs := ha.2.up hb.1
    exact g6T.tRI hc.1 hb.2 h hf hh hs.2 hs.1
  | fork n docL docR ih il =>
    simp only [gkK,Bool.and_eq_true] at hc
    exact rules.fork n (ih hc.1) (il hc.2)
  | divide n docL docR ih il =>
    simp only [gkK,Bool.and_eq_true] at hc
    exact rules.divide n (ih hc.1) (il hc.2)

theorem gb4.pin {h n : ℕ} {L : List gjB} (R : gXp)
    (hx : gkK (gXe.band h) (pick L n) Fx R = true) :
    gb4.{v} h L n Fx := gkK.sound hx


end gXp
end aaa.aeP
end
