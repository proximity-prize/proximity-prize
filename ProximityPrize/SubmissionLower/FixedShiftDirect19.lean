import ProximityPrize.SubmissionLower.FixedShiftCode19
set_option Elab.async false
set_option linter.all false
set_option autoImplicit false
set_option maxHeartbeats 28000000
set_option maxRecDepth 56000
noncomputable section
namespace Aster71.Layers
open Road19
universe v
open Track19
namespace Road19

open Tests.Fleet19 Rush19
local infixl:65 " +ₙ " => Nat.add
local infixl:65 " -ₙ " => Nat.sub
local infixl:70 " *ₙ " => Nat.mul
local infixl:70 " /ₙ " => Nat.div
local infixl:70 " %ₙ " => Nat.mod
local infixr:80 " ^ₙ " => Nat.pow
local infix:50 " ≤ₙ " => Nat.ble
local infix:50 " =ₙ " => Nat.beq
def windows (Fx : Field19) (H : Drift19) (A : Anchor19) :=
 let x := bottom Fx.V.b1 (335 -ₙ A.r)
 let y := bottom Fx.V.u1 (145 -ₙ A.w)
 let i := (H.u +ₙ 2) /ₙ 3
 let b := bottom Fx.E.b1 (x -ₙ i)
 let u := bottom Fx.E.u1 (y -ₙ H.u)
 let B := top Fx.V.b0 (Fx.E.b0 +ₙ i)
 let U := top Fx.V.u0 (Fx.E.u0 +ₙ H.u)
 let z := x -ₙ Fx.E.b0
 let Fy := bottom y (bottom (u +ₙ 3 *ₙ z) (b +ₙ z +ₙ 81))
 (⟨⟨B,U,x,Fy⟩,⟨Fx.E.b0,Fx.E.u0,b,u⟩⟩ : Field19)

def off (Fx : Field19) (H : Drift19) (A : Anchor19) :=
 let W := windows Fx H A
 (A.need && (H.u =ₙ 0)) ||
 (W.V.b1 +ₙ 1 ≤ₙ W.V.b0) || (W.V.u1 +ₙ 1 ≤ₙ W.V.u0) ||
 (W.E.b1 +ₙ 1 ≤ₙ W.E.b0) || (W.E.u1 +ₙ 1 ≤ₙ W.E.u0) ||
 (35 *ₙ W.E.b1 +ₙ 118 *ₙ W.E.u1 +ₙ 1 ≤ₙ 4939) ||
 (3 *ₙ W.E.b1 +ₙ 1 ≤ₙ W.E.u0) || (W.E.b1 +ₙ 82 ≤ₙ W.E.u0)

def inside (W Fy : Field19) :=
 (Fy.V.b0 ≤ₙ W.V.b0) && (W.V.b1 ≤ₙ Fy.V.b1) && (Fy.V.u0 ≤ₙ W.V.u0) && (W.V.u1 ≤ₙ Fy.V.u1) &&
 (Fy.E.b0 ≤ₙ W.E.b0) && (W.E.b1 ≤ₙ Fy.E.b1) && (Fy.E.u0 ≤ₙ W.E.u0) && (W.E.u1 ≤ₙ Fy.E.u1)

def pool (G : Track19) (A F : Anchor19) :=
 let a := G.point A
 let b := G.point F
 let p := a.toNat +ₙ (-b).toNat
 let q := b.toNat +ₙ (-a).toNat
 let d := p -ₙ q
 let x := A.C.toNat +ₙ (-F.C).toNat
 let y := F.C.toNat +ₙ (-A.C).toNat
 let T := x +ₙ A.tax *ₙ A.E
 (F.r ≤ₙ A.r) && (F.w ≤ₙ A.w) && (q ≤ₙ p) && (x ≤ₙ y +ₙ G.tax *ₙ d) &&
 (T ≤ₙ y +ₙ G.tax *ₙ (d +ₙ A.E)) && (T ≤ₙ y +ₙ G.tax *ₙ F.E)

def allowed (Fx Fy : Field19) (H : Drift19) (G : Track19) (F A : Anchor19) :=
 off Fx H A || (inside (windows Fx H A) Fy && pool G A F)

variable {Fx Fy : Field19} {H : Drift19} {A F : Anchor19} {G : Track19}
private theorem bottom_eq (x y : ℕ) : bottom x y = min x y := by
  unfold bottom
  cases h : Nat.ble x y
  · have hy : y < x := lt_of_not_ge (fun hx => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr hx)))
    exact (min_eq_right hy.le).symm
  · exact (min_eq_left (Nat.ble_eq.mp h)).symm

private theorem top_eq (x y : ℕ) : top x y = max x y := by
  unfold top
  cases h : Nat.ble x y
  · have hy : y < x := lt_of_not_ge (fun hx => Bool.false_ne_true (h.symm.trans (Nat.ble_eq.mpr hx)))
    exact (max_eq_left hy.le).symm
  · exact (max_eq_right (Nat.ble_eq.mp h)).symm

theorem windows_eq (Fx : Field19) (H : Drift19) (A : Anchor19) :
    windows Fx H A = Fx.restrict A H := by
  simp only [windows, bottom_eq,top_eq]
  rfl

theorem off.sound (h : off Fx H A = true) : Fx.irrelevant A H := by
  simp only [off,windows_eq,Bool.or_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.ble_eq] at h
  unfold Field19.irrelevant Field19.empty
  rcases h with ((((((h | h) | h) | h) | h) | h) | h) | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr (Or.inl h)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h))))))

theorem inside.sound (h : inside Fx Fy = true) : Fx.within Fy := by
  simp only [inside,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,d⟩,e⟩,f⟩,g⟩,i⟩ := h
  exact ⟨a,b,c,d,e,f,g,i⟩

theorem pool.sound (h : pool G A F = true) : G.pools A F := by
  simp only [pool,Bool.and_eq_true,Nat.ble_eq] at h
  obtain ⟨⟨⟨⟨⟨hr,hw⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩ := h
  let a := G.point A
  let b := G.point F
  let d := a.toNat + (-b).toNat - (b.toNat + (-a).toNat)
  let x := A.C.toNat + (-F.C).toNat
  let y := F.C.toNat + (-A.C).toNat
  change b.toNat + (-a).toNat ≤ a.toNat + (-b).toNat at h₀
  have hd : G.point A - G.point F = (d:ℤ) := by change a - b = _; unfold d;clear * - h₀; omega
  have hc : A.C + y = F.C + x := by unfold x y; clear * -; omega
  have hx : (x:ℤ) ≤ y + (G.tax:ℤ)*d := by exact_mod_cast (show x ≤ y + G.tax*d from h₁)
  have hy : (x:ℤ) + (A.tax:ℤ)*A.E ≤ y + (G.tax:ℤ)*(d+(A.E:ℤ)) := by
    exact_mod_cast (show x + A.tax*A.E ≤ y + G.tax*(d+A.E) from h₂)
  have hz : (x:ℤ) + (A.tax:ℤ)*A.E ≤ y + (G.tax:ℤ)*F.E := by
    exact_mod_cast (show x + A.tax*A.E ≤ y + G.tax*F.E from h₃)
  unfold Track19.pools
  dsimp only
  rw [hd]
  exact ⟨hr,hw,by omega,by omega,by omega,by clear * - hc hz; omega⟩

theorem allowed.sound (h : allowed Fx Fy H G F A = true) :
    Fx.irrelevant A H ∨ ((Fx.restrict A H).within Fy ∧ G.pools A F) := by
  simp only [allowed,windows_eq,Bool.or_eq_true,Bool.and_eq_true] at h
  exact h.imp off.sound (fun hx => ⟨inside.sound hx.1,pool.sound hx.2⟩)

def peel : ℕ → ℕ → Grade19 × ℕ
 | 0, _ => (.skip,0)
 | d+1, n =>
   atomN n fun n =>
   let tag := n %ₙ 4
   let rest := Nat.shiftRight n 2
   bif tag =ₙ 0 then (.skip,rest)
   else bif tag =ₙ 3 then
     (.pay (payload 1 rest),Nat.shiftRight rest 16)
   else
     let l := peel d rest
     let r := peel d l.2
     (.fork (tag =ₙ 2) l.1 r.1,r.2)

def buck (E V : Extent19) (z : ℕ) : Glide19 :=
 let code := Nat.shiftRight z 3 %ₙ 64
 let i := Nat.shiftRight z 17
 let v := 2 *ₙ E.u1 -ₙ 5
 let d := Nat.shiftRight 6001399688063690529 (8 *ₙ ((code -ₙ 1) %ₙ 8)) %ₙ 256
 let s := top (40 *ₙ (E.b1 -ₙ 1)) (v *ₙ d)
 let f := bif code ≤ₙ 8 then 7766500000 else 13929428529
 let p := Nat.shiftLeft (Nat.shiftRight i 6 %ₙ 512) (i %ₙ 64)
 let q := s *ₙ v *ₙ 6 *ₙ f *ₙ f
 let h := 2 *ₙ p *ₙ q
 let a := 118023 *ₙ m v E.b1 E.u1 s 144503 63003 *ₙ top (2890060 *ₙ v) (63003 *ₙ s)
 let k := m v E.b1 E.u1 s V.b1 V.u1
 let t := i ≤ₙ 32767
 let c := bif t then 4320 else 8640
 let j := bif t then 3 else 1
 ⟨s,v,f,118023,0,0,p,round (p *ₙ p *ₙ q +ₙ a *ₙ (c +ₙ j *ₙ k *ₙ f)) h,
  round (a *ₙ c *ₙ naa8) h⟩

def baseTicket (A : Anchor19) (E V : Extent19) (z : ℕ) :=
 let p := buck E V z
 let l := basis p A E V (Track19.flat E (z %ₙ 8)) (Nat.shiftRight z 9 %ₙ 16) 1
 {p with slope := Glide19.value (flt l)}

def clean (E : Extent19) (k : Extent19 → Bool) :=
 atomN E.b0 fun b => atomN E.b1 fun c =>
 atomN E.u0 fun u => atomN E.u1 fun v =>
 k ⟨b,u,c,v⟩

def thin (G : Track19) (A : Anchor19) (V E : Extent19) : Grade19 → Bool
 | .skip => openLow E
 | .pay z => atomN z fun z => clean E fun E => Rush19.low G A V E (baseTicket A E V z) (z %ₙ 8)
 | .fork u l r => thin G A V (E.chop u false) l && thin G A V (E.chop u true) r

open Tests Finset
variable {V E : Extent19} {s l r : Grade19} {pay : Bool}

theorem thin.sound {j g B U R W : ℕ} {t : ℚ} (h : thin G A V E s = true)
    (hp : Frugal19 j g t) (hv : V.has B U) (he : E.has j g)
    (hz : G.valid A V) (hr : A.r ≤ R) (hw : A.w ≤ W) (wide : Bool) :
    nag3 wide j g B U R W t (G.refund j g) := by
  induction s generalizing E with
  | skip => exact False.elim (hp.not_open he (openLow.sound h))
  | pay a =>
    change Rush19.low G A V E (baseTicket A E V a) (a %ₙ 8) = true at h
    exact (Rush19.low.sound h).sound hp he hv hz.1 hr hw wide
  | fork u _ _ hl hr' =>
    simp only [thin,Bool.and_eq_true] at h
    rcases he.chop u with hx|hx
    · exact hl h.1 hx
    exact hr' h.2 hx

section
variable {α : Type*} {j g : ℕ} {t : ℚ} {G : Track19}
    {V E : Extent19} {A F : Anchor19} {H : Drift19} {D K S : Finset α}
    {b u : α → ℕ} {m : α → ℚ} {see : α → Bool}
    {wide pay : Bool} {s l r : Grade19}

def sure (G : Track19) (F : Anchor19) (H : Drift19) (V E : Extent19)
    (pay : Bool) (s l r : Grade19) : Prop :=
  G.valid F V ∧ G.hotAudit F H V E pay s = true ∧
    (pay=true → thin G F V naD1 l = true ∧
      (if H.u=0 then G.k=0 else G.hotCheck F H V (whole H) r = true))

instance : Decidable (sure G F H V E pay s l r) := by unfold sure;infer_instance

theorem sure.sound (hv : sure G F H V E pay s l r) (hpool : G.pools A F)
    (h : ShiftMix19 j g t D K S b u m see) (hf : A.covers wide D K b u m see)
    (hh : assigned H K b u m) (he : E.has j g)
    (hV : V.has (j+(∑i∈K,b i)+∑i∈S,b i) (g+(∑i∈K,u i)+∑i∈S,u i)) :
    na6t wide j g t D K S b u m see := by
  obtain ⟨ξ,e,ha,hξ,hξ'⟩ := hf
  let B := j+(∑i∈K,b i)+∑i∈S,b i
  let U := g+(∑i∈K,u i)+∑i∈S,u i
  have hj : j≤B := by unfold B;omega
  have hg : g≤U := by unfold U;omega
  obtain ⟨v,h₀,h₁,hcost,hpay⟩ := hpool.apply ha hV hv.1 h.hB h.hU hj hg
    (g-j+(∑i∈K, (u i-b i))+(∑i∈S, (u i-b i))+(∑i∈D, (u i-b i)))
  have hr := hpool.1.trans ha.small
  have hw := hpool.2.1.trans ha.few
  have hq := income_sum fun i hi => (h.extra i hi).2
  have ⟨hk,hk'⟩ := totalU fun i hi => (h.second i hi).1
  have ⟨hs,hs'⟩ := totalU fun i hi => (h.extra i hi).1
  have hD := h.hD
  obtain ⟨hu,hleft,hright⟩ := hh.total
  have hd : j+(H.u+2)/3 ≤ B := by unfold B;clear * - hj hg hk hk' hs hs' hD hu; omega
  have hw₁ : g+H.u ≤ U := by unfold U;omega
  have hp : G.Subject F H j g B U t v (drift K b u m) := by
    refine ⟨h.first,hd,hw₁,by unfold B U;omega,by unfold B U;clear * - hj hk' hs' hD; omega,h₁,h₀,hleft,hright,?_⟩
    have hp := hpay.trans h.mass
    rw [show B-j = (∑i∈K,b i)+(∑i∈S,b i) by unfold B;omega,
        show U-g = (∑i∈K,u i)+(∑i∈S,u i) by unfold U;omega,income_add] at hp
    unfold drift
    linarith only [hp,hq]
  obtain ⟨hy,offer⟩ := hotAudit.sound hv.2.1 hp hV he hv.1 hr hw
  obtain ⟨W,hμ,hV',hz,hz',hhotGlide,hcharge⟩ := offer wide
  obtain ⟨ha₀,ha₁⟩ := hv.2.2 hy
  obtain ⟨η,hη,hη'⟩ := hh.hotBill h.second hV hv.1 hr hw ha₁ wide
  have hminor (i) (hi : i∈S) := thin.sound ha₀ (h.extra i hi).1 hV
    (h.extra i hi).1.extent hv.1 hr hw wide
  refine ⟨hμ,η,fun i => G.refund (b i) (u i),ξ,?_,hhotGlide,hη',hminor,hξ'⟩
  rw [refund_sum]
  have hh' := hξ.trans hcost
  have hη₀ := le_sub_iff_add_le.mpr hη
  refine le_trans (add_le_add (add_le_add (add_le_add le_rfl hη₀) le_rfl) hh') ?_
  exact balance (j:=j) (g:=g) (B:=∑ i∈K,b i) (U:=∑ i∈K,u i)
    (c:=∑i∈S,b i) (v:=∑i∈S,u i) hV' hz hz' hr hw hcharge

end
def tileB (G : Track19) (F : Anchor19) (H : Drift19) (V E : Extent19)
    (pay : Bool) (s l r : Grade19) :=
  decide (G.valid F V) && mainCheck G F H V E pay s &&
    (if pay then thin G F V naD1 l &&
       (if H.u=0 then decide (G.k=0) else topCheck G F H V (whole H) r) else true)

theorem tileB.sound (h : tileB G A H V E pay s l r = true) : sure G A H V E pay s l r := by
  simp only [tileB,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,mainCheck.sound h.1.2,?_⟩
  intro hp
  have hc := h.2
  rw [if_pos hp, Bool.and_eq_true] at hc
  refine ⟨hc.1,?_⟩
  split
  · rename_i hx
    simpa only [if_pos hx,decide_eq_true_eq] using hc.2
  · rename_i hx
    exact topCheck.sound (by simpa only [if_neg hx] using hc.2)

def unpackTree19 : ℕ → ℕ → Grade19 × ℕ
 | 0, _ => (.skip,0)
 | d+1, n =>
   atomN n fun n =>
   let tag := n %ₙ 4
   let rest := Nat.shiftRight n 2
   bif tag =ₙ 0 then (.skip,rest)
   else bif tag =ₙ 3 then
     let b := bif (Nat.shiftRight rest 3 %ₙ 64) =ₙ 0 then 129 else 69
     (.pay (rest %ₙ (Nat.shiftLeft 1 b)),Nat.shiftRight rest b)
   else
     let l := unpackTree19 d rest
     let r := unpackTree19 d l.2
     (.fork (tag =ₙ 2) l.1 r.1,r.2)

def unpack19 (n : ℕ) := (unpackTree19 20 n).1

def speedRun (H : Drift19) (L : Keys) (Fx : Field19) : Road19 → Bool
  | .stop => L.all fun p => off Fx H p.1
  | .ticket Fy G F p l r =>
      tileB G F H Fy.V Fy.E (l != 0) (unpack19 p) (peel 20 l).1 (unpack19 r) &&
      L.all fun x => allowed Fx Fy H G F x.1
  | .fork n s t => speedRun H L (Fx.left n) s && speedRun H L (Fx.right n) t
  | .divide n s t => speedRun H (yes L n) Fx s && speedRun H (no L n) Fx t

variable {H : Drift19} {L : Keys} {Fx : Field19} {R : Road19}
theorem speedRun.sound (hc : speedRun H L Fx R = true) : rules.{v} H L Fx := by
  induction R generalizing L Fx with
  | stop =>
    intro α j g t D K S b u m see wide A k hk h hf hh hx
    simp only [speedRun,List.all_eq_true,decide_eq_true_eq] at hc
    exact (((Field19.real h hf hh).live hx).1 (off.sound (hc _ hk))).elim
  | ticket Fy G F p l r =>
    intro α j g t D K S b u m see wide A k hk h hf hh hx
    simp only [speedRun,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hc
    have ha := (Field19.real h hf hh).live hx
    have hb := (allowed.sound (hc.2 _ hk)).resolve_left ha.1
    have hs := ha.2.up hb.1
    exact sure.sound (tileB.sound hc.1) hb.2 h hf hh hs.2 hs.1
  | fork n s t ih il =>
    simp only [speedRun,Bool.and_eq_true] at hc
    exact rules.fork n (ih hc.1) (il hc.2)
  | divide n s t ih il =>
    simp only [speedRun,Bool.and_eq_true] at hc
    exact rules.divide n (ih hc.1) (il hc.2)

theorem route.speed {h n : ℕ} {L : List Anchor19} (R : Road19)
    (hx : speedRun (Track19.band h) (pick L n) Fx R = true) :
    route.{v} h L n Fx := speedRun.sound hx

end Road19
end Aster71.Layers
end
