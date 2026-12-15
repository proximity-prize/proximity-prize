import ProximityPrize.SubmissionLower.Arithmetic86
import ProximityPrize.SubmissionLower.Dual84
import ProximityPrize.SubmissionLower.Pack86
import ProximityPrize.SubmissionLower.Proof08Tables

/-!
Recover an unrounded direct comparison at the actual chart, including
the residual debit for the complete early product. The simultaneous
modes allow 1920*u per unit of index to cover all rounding losses.
-/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 1800000
namespace Koala6979.Solve12
noncomputable section

open K1_13 (Shape InBox)
open Koala6978.Jet4.Subcase2bCore (B_A B_A_mono_left B_A_mono_right)
open Part41 (ch chart clip residual bank lowerBox)
open Proof07 (Eligible PairCheck Packing dot smallCost)
open Proof07.Retained (vFull vDiv)
open Proof08 (Plan Allows Certified LowCertified certifiedDelay prefixPlan PrefixCase quota)

def Direct (z x:Shape) (u fee:ℕ):Prop:=
  (x.t = 0 → u * B_A (chart (lowerBox x)) (ch x) (clip (lowerBox x)) ≤ fee) ∧
  (0 < x.t → (∃ e,10 < e ∧ e ≤ certifiedDelay x.b x.j (z.b+5*z.j) ∧
    u * B_A (chart x) (ch x) (clip (residual z (e-14))) ≤ (e-3)*fee) ∨
    (300 ≤ x.b+5*x.j ∧ u * B_A (chart x) (ch x) (clip bank) ≤ 283*fee))

variable {p:Plan} {x y z r s:Shape} {m n u v e:ℕ}

theorem cert_mono (x:Shape) (hn:0 < x.b+5*x.j) (hu:u ≤ v) (hv:v ≤ 71) :
    certifiedDelay x.b x.j u ≤ certifiedDelay x.b x.j v:=by
  refine max_le_max ?_ le_rfl
  obtain ⟨ha,hb⟩:= (Proof08.delay_exact hn hv).mp (le_refl _)
  exact (Proof08.delay_exact hn (hu.trans hv)).mpr ⟨ha,
    (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_right _ hu) _)).trans hb⟩

theorem delay_ceiling (x:Shape) (hn:0 < x.b+5*x.j) (hv:v ≤ 71) :
    certifiedDelay x.b x.j v ≤ 307:=by
  apply max_le
  · apply (Proof08.delay_exact hn hv).mpr
    refine ⟨by decide,?_⟩
    rw [show Part28.mass - 307*Part28.supportSize = 0 by decide,mul_zero,zero_add]
    exact (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hv)).trans (by decide)
  · unfold Proof08.corner Proof08.floor85
    split_ifs <;> decide

/-- Even after undoing the floor at denominator 1920*d, the available
1919 per unit of d suffices. The upper multiple of 480 is excluded. -/
theorem round_back {a d:ℕ} (hd:0 < d) (hd' :d ≤ 480)
    (ha:a % 480 = 0) (h:a / (1920*d) ≤ n):a ≤ d*(1920*n+1919):=by
  have hu:= (Nat.div_lt_iff_lt_mul (show 0 < 1920*d by omega)).mp
    (Nat.lt_succ_of_le h)
  rw [show (n+1)*(1920*d) = 480*(4*(n+1)*d) by ring] at hu
  have he:d*(1920*n+1919) + d = 480*(4*(n+1)*d):=by ring
  omega

theorem clip_mono (h:InBox x y):InBox (clip x) (clip y):=
  ⟨max_le_max h.1 h.2.1,h.2.1,min_le_min h.2.2 (Nat.div_le_div_right h.2.1)⟩

theorem enlarge {a a' :Shape} (ha:1 ≤ a.t)
    (hx:3*x.t ≤ x.j) (hh:InBox a a') (hs:InBox x s) (hr:InBox y z) :
    B_A (chart a) (ch x) (clip y) ≤ B_A (chart a') (ch s) (clip z):=by
  have hc:=chart_valid (s:=a') (ha.trans hh.2.2)
  have ho:Ok (ch x):= ⟨le_max_right _ _,hx⟩
  have h:=price_mono (chart_valid ha) hc ho (Proof07.clip_chamber y) (chart_mono hh)
  have h' :=B_A_mono_right (g₀:=chart a') hc.1 hc.2.1 hc.2.2
    (p:=ch x) ho (clip_mono hr)
  exact (h.trans h').trans (B_A_mono_left hc.1 hc.2.1 hc.2.2 (Proof07.clip_chamber z)
    ⟨max_le_max hs.1 hs.2.1,hs.2.1,hs.2.2⟩)

theorem ticket (cert:Certified p ∧ LowCertified p)
    (hx:Eligible ⟨p.X,p.Y,p.Z⟩ x) (hm:x.b+5*x.j ≤ p.M) (ext:Proof08.Eligible84 p x.b x.j)
    (hv:p.v ≤ z.b+5*z.j) (hz:z.b+5*z.j ≤ 71) (hc:InBox p.cut z) :
    ∃ n,Allows p x.b x.j n ∧ Direct z x 1 (1920*n+1919):=by
  obtain ⟨⟨hb,hj,ht⟩,hx₁,hx₂,h3,h2⟩:=hx
  change x.t ≤ p.Z at ht
  have hn:0 < x.b+5*x.j:=by omega
  by_cases h0:x.t = 0
  · obtain ⟨b,j,hb',hj',ha⟩:=cert.2 x.b x.j hx₁ hx₂ hb hj (by omega) hm ext
    refine ⟨Proof08.lowerFee b j,ha,?_,fun hp => (hp.ne' h0).elim⟩
    intro _
    let s:Shape:= ⟨b,j,0⟩
    have hs:InBox x s:= ⟨hb',hj',h0.le⟩
    have hl:InBox (lowerBox x) (lowerBox s):=
      ⟨Nat.succ_le_succ hb',Nat.succ_le_succ hj',le_rfl⟩
    rw [one_mul]
    refine (enlarge (a:=lowerBox x) le_rfl h3 hl hs hl).trans ?_
    rw [Proof08.naturalCost_eq]
    have bound (m:ℕ):m ≤ 1920*(m/1920)+1919:=by omega
    exact bound _
  obtain ⟨e,a,he,hd,ha,hal⟩:=cert.1 x.b x.j hx₁ (by omega) hb hj
    (by omega) (by omega) hm ext
  refine ⟨Proof08.fee p a e,hal,fun h' => (h0 h').elim,?_⟩
  intro ht'
  have hx' :InBox x a:=
    ⟨ha.1,ha.2.1,(le_min ht (show x.t ≤ x.j/3 by omega)).trans ha.2.2⟩
  rcases hd with hd | ⟨hmed,rfl,hzero⟩
  case inr =>
    refine Or.inr ⟨hmed,?_⟩
    rw [one_mul]
    refine round_back (by decide) (by decide)
      (price_multiple (p:=ch x) (q:=clip bank) (chart_valid ht') ⟨le_max_right _ _,h3⟩
        (Proof07.clip_chamber _)) ?_
    have hh:=enlarge (y:=bank) (z:=bank) ht' h3 hx' hx' ⟨le_rfl,le_rfl,le_rfl⟩
    rw [Proof08.fastPrice_eq a] at hh
    unfold Proof08.fee
    rw [hzero]
    exact Nat.div_le_div_right hh
  have h:e ≤ certifiedDelay x.b x.j (z.b+5*z.j):=hd.trans (cert_mono x hn hv hz)
  refine Or.inl ⟨e,he,h,?_⟩
  have hcut:InBox (residual z (e-14)) (residual p.cut (e-14)):=
    ⟨Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hc.1) _,
      Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hc.2.1) _,
      Nat.sub_le_sub_left (Nat.mul_le_mul_left _ hc.2.2) _⟩
  have hu:=h.trans (delay_ceiling x hn hz)
  rw [one_mul]
  refine round_back (by omega) (by omega)
    (price_multiple (p:=ch x) (q:=clip (residual z (e-14)))
      (chart_valid ht') ⟨le_max_right _ _,h3⟩ (Proof07.clip_chamber _)) ?_
  have hh:=enlarge ht' h3 hx' hx' hcut
  rw [Proof08.fastPrice_eq a] at hh
  exact Nat.div_le_div_right hh

theorem Direct.scale (h:Direct z x 1 m) (hu:u*m ≤ n):Direct z x u n:=by
  constructor
  · intro hz
    have h₀:=h.1 hz
    rw [one_mul] at h₀
    exact (Nat.mul_le_mul_left _ h₀).trans hu
  · intro ht
    rcases h.2 ht with ⟨e,he,hd,h₀⟩ | ⟨hmed,h₀⟩
    case inr =>
      rw [one_mul] at h₀
      refine Or.inr ⟨hmed,(Nat.mul_le_mul_left u h₀).trans ?_⟩
      rw [mul_left_comm]
      exact Nat.mul_le_mul_left _ hu
    rw [one_mul] at h₀
    refine Or.inl ⟨e,he,hd,(Nat.mul_le_mul_left u h₀).trans ?_⟩
    rw [mul_left_comm]
    exact Nat.mul_le_mul_left _ hu

def raiseIndex (s:Shape) (u:ℕ):Shape:=
  ⟨s.b,s.j+1920*u,s.t⟩

theorem raise_pack (h:Packing r s) (u:ℕ):Packing r (raiseIndex s u):=by
  have more {a:Shape} (ha:PairCheck r s a):PairCheck r (raiseIndex s u) a:=by
    intro x hx
    have hle:dot s a ≤ dot (raiseIndex s u) a:=by
      simp only [dot,raiseIndex]
      rw [add_mul]
      omega
    obtain ⟨h₁,h₂⟩:=ha x hx
    exact ⟨h₁.trans hle,fun y hy hby hjy hiy => (h₂ y hy hby hjy hiy).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le_sub_right hle _))⟩
  exact ⟨more h.first,more h.second,more h.third⟩

theorem simultaneous (mode:p = Proof08.full ∨ p = Proof08.divided ∨ p = Proof08.boosted ∨ p = Proof08.booster)
    (cut:InBox p.cut z)
    (hz:z.b+5*z.j ≤ 71) (hv:p.v ≤ z.b+5*z.j)
    (hx:Eligible bank x) (hm:x.b+5*x.j ≤ p.M) (ext:Proof08.Eligible84 p x.b x.j) :
    Direct z x p.u (smallCost p.a (raiseIndex ⟨p.p,p.r,0⟩ p.u) x):=by
  have cert:Certified p ∧ LowCertified p:=by
    rcases mode with rfl | rfl | rfl | rfl
    · exact Proof08.full_cert
    · exact Proof08.divided_cert
    · exact Proof08.boosted_cert
    · exact Proof08.booster_cert
  have fit:Eligible ⟨p.X,p.Y,p.Z⟩ x:=by
    refine ⟨?_,hx.2⟩
    have ht:=hx.2.2.2.1
    rcases mode with rfl | rfl | rfl | rfl <;>
      simp only [Proof08.full,Proof08.divided,Proof08.boosted,Proof08.booster,InBox] at hm ⊢ <;> omega
  obtain ⟨n,ha,h⟩:=ticket cert fit hm ext hv hz cut
  have hu:0 < p.u:=by rcases mode with rfl | rfl | rfl | rfl <;> decide
  have hq:= (Or.resolve_left ha (fun h => hu.ne' h.1)).2
  apply h.scale
  have hg:p.u*1919 ≤ (1920*p.u)*x.j:=by
    have h₁:=Nat.mul_le_mul_left (1920*p.u) hx.2.2.1
    omega
  calc
    p.u*(1920*n+1919) = 1920*p.u*n + p.u*1919:=by ring
    _ ≤ quota p x.b x.j + (1920*p.u)*x.j:=Nat.add_le_add hq hg
    _ = _:=by
      simp only [smallCost,raiseIndex,quota,Proof07.debit,add_mul,add_assoc]

theorem Direct.mono {a b:ℕ} (h:Direct z x u a) (hle:a ≤ b) : Direct z x u b:=by
  constructor
  · intro ht
    exact (h.1 ht).trans hle
  intro ht
  rcases h.2 ht with ⟨e,he,hc,hp⟩|⟨hc,hp⟩
  · exact Or.inl ⟨e,he,hc,hp.trans (Nat.mul_le_mul_left _ hle)⟩
  · exact Or.inr ⟨hc,hp.trans (Nat.mul_le_mul_left _ hle)⟩

open Pass86 (floorV floorL)

theorem medium86 (hz:z.b+5*z.j ≤ 71) (hx:Eligible bank x) (hm:x.b+5*x.j < 335) :
    Direct z x 1 (min (dot floorV x) (floorL*x.j)):=by
  have hcut : x.b ≤ 4663200*x.j/13920:=by have:=hx.2.2.1;omega
  have he:Proof08.Eligible84 Proof08.full x.b x.j:=by intro;omega
  have he':Proof08.Eligible84 Proof08.divided x.b x.j:=by intro;omega
  by_cases w:dot floorV x ≤ floorL*x.j
  · rw [min_eq_left w]
    have h:=simultaneous (p:=Proof08.full) (Or.inl rfl) ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩
      hz (Nat.zero_le _) hx (by change x.b+5*x.j ≤ 334;omega) he
    apply h.mono
    change 1860000000000000000*min x.b (4663200*x.j/13920)+10450000000000000000*x.j ≤ _
    rw [min_eq_left hcut]
    simp [dot,floorV]
  rw [min_eq_right (le_of_not_ge w)]
  have h:=simultaneous (p:=Proof08.divided) (Or.inr (Or.inl rfl))
    ⟨Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩ hz (Nat.zero_le _) hx
    (by change x.b+5*x.j ≤ 334;omega) he'
  apply h.mono
  change 0*Proof07.debit 0 x+15043000000000000000*x.j ≤ _
  simp [floorL]

def minBoost85:Shape:=⟨Proof08.boosted.p,Proof08.boosted.r,0⟩

def Available85 (v:Shape):Prop:=
  minBoost85.j ≤ v.j ∧ minBoost85.b+minBoost85.j ≤ v.b+v.j

theorem boosted_item (hz:z.b+5*z.j ≤ 71) (h:InBox ⟨5,5,1⟩ z)
    (hv:42 ≤ z.b+5*z.j) (good:Available85 s)
    (hx:Eligible bank x) (hm:¬ Dual84.Large 313 x.b x.j) :
    Direct z x 288 (smallCost 13920 (raiseIndex s 288) x):=by
  have hh:Direct z x 288 (smallCost 13920 (raiseIndex minBoost85 288) x):=
    simultaneous (p:=Proof08.boosted) (Or.inr (Or.inr (Or.inl rfl))) h hz hv hx
      (by change x.b+5*x.j ≤ 312; unfold Dual84.Large at hm; omega)
      (by intro t; exact (by decide : (288:ℕ) ≠ 1) t |>.elim)
  apply hh.mono
  have hcut:= (Proof07.debit_bound 13920 x).2
  have hsum:=Nat.mul_le_mul_right (Proof07.debit 13920 x) good.2
  have hrem:=Nat.mul_le_mul_right (x.j-Proof07.debit 13920 x) good.1
  simp only [smallCost,raiseIndex,add_mul]
  rw [add_mul,add_mul] at hsum
  rw [Nat.mul_sub, Nat.mul_sub] at hrem
  have le:=Nat.mul_le_mul_left minBoost85.j (show Proof07.debit 13920 x ≤ x.j by omega)
  have le':=Nat.mul_le_mul_left s.j (show Proof07.debit 13920 x ≤ x.j by omega)
  omega

def minBoost86:Shape:=⟨Proof08.booster.p,Proof08.booster.r,0⟩

def Available86 (v:Shape):Prop:=
  minBoost86.j ≤ v.j ∧ minBoost86.b+minBoost86.j ≤ v.b+v.j

theorem booster_item (hz:z.b+5*z.j ≤ 71) (h:InBox ⟨5,5,1⟩ z)
    (hv:42 ≤ z.b+5*z.j) (good:Available86 s)
    (hx:Eligible bank x) (hm:¬ Dual84.Large 326 x.b x.j) :
    Direct z x 293 (smallCost 13920 (raiseIndex s 293) x):=by
  have hh:Direct z x 293 (smallCost 13920 (raiseIndex minBoost86 293) x):=
    simultaneous (p:=Proof08.booster) (Or.inr (Or.inr (Or.inr rfl))) h hz hv hx
      (by change x.b+5*x.j ≤ 325; unfold Dual84.Large at hm; omega)
      (by intro t; exact (by decide : (293:ℕ) ≠ 1) t |>.elim)
  apply hh.mono
  have hcut:= (Proof07.debit_bound 13920 x).2
  have hsum:=Nat.mul_le_mul_right (Proof07.debit 13920 x) good.2
  have hrem:=Nat.mul_le_mul_right (x.j-Proof07.debit 13920 x) good.1
  simp only [smallCost,raiseIndex,add_mul]
  rw [add_mul,add_mul] at hsum
  rw [Nat.mul_sub, Nat.mul_sub] at hrem
  have le:=Nat.mul_le_mul_left minBoost86.j (show Proof07.debit 13920 x ≤ x.j by omega)
  have le':=Nat.mul_le_mul_left s.j (show Proof07.debit 13920 x ≤ x.j by omega)
  omega

def PrefixTest (z box:Shape) (cap:ℕ):Prop:=
  box.b < K1.p ∧ ∀ x,Eligible box x →
    ∃ n,Direct z x 1 (1920*n+1919) ∧ box.j*n/x.j ≤ cap

theorem prefix_test {b j l cap:ℕ} (tab:PrefixCase b j n l)
    (hb:z.b = b) (hj:z.j = j) (ht:Part28.third b j ≤ z.t)
    (hz:z.b+5*z.j ≤ 71) (hle:l ≤ cap):PrefixTest z (Part27.rootBox b j n) cap:=by
  let p:=prefixPlan b j n l
  refine ⟨by cases tab <;> decide,?_⟩
  intro x hx
  have hfit:Eligible ⟨p.X,p.Y,p.Z⟩ x:=hx
  have hm:x.b+5*x.j ≤ p.M:=
    Nat.add_le_add hfit.1.1 (Nat.mul_le_mul_left 5 hfit.1.2.1)
  have hv:p.v ≤ z.b+5*z.j:=Nat.add_le_add hb.ge (Nat.mul_le_mul_left 5 hj.ge)
  have hcut:InBox p.cut z:= ⟨hb.ge,hj.ge,ht⟩
  obtain ⟨k,ha,h⟩:=ticket tab.cert hfit hm (by intro h; exact (by decide : (0:ℕ) ≠ 1) h |>.elim) hv hz hcut
  have h₀:p.u = 0:=rfl
  have hq:= (Or.resolve_right ha (fun h => h.1.ne' h₀)).2
  refine ⟨k,h,le_trans ?_ hle⟩
  have hidx:=hx.2.2.1
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul (by omega:0 < x.j),Nat.mul_comm (l+1)]
  exact hq

end
end Koala6979.Solve12
