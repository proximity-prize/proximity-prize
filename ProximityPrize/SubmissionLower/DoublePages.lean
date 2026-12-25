import ProximityPrize.SubmissionLower.FacetChain
import ProximityPrize.SubmissionLower.DoubleMomentCount
import ProximityPrize.SubmissionLower.DoubleMomentDepth
import ProximityPrize.SubmissionLower.DoubleMomentDegree
import ProximityPrize.SubmissionLower.DoubleMomentPoles
import ProximityPrize.SubmissionLower.DoubleRowTwo
import ProximityPrize.SubmissionLower.DoubleGuard
import ProximityPrize.SubmissionLower.CroppedPages

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 22000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Swell
open Finset DoubleCut Biv Banner Contact
open scoped Classical
variable {a b c d e f g h i j k l m n p q r s t u v w z q₀ r₀ : ℕ}
variable {L δ i' h' k' : ℕ}

structure WindowFit (a w z q₀ : ℕ) : Prop where
  cap : Clipped.Fits a w z
  large : 2*z+2≤q₀
  small : 2*q₀≤w
  short : w≤2*q₀+z

def fitD (a w z q₀ : ℕ) :=
  fitsTest a w z && decide (2*z+2≤q₀ ∧ 2*q₀≤w ∧ w≤2*q₀+z)

theorem fitD_sound (h : fitD a w z q₀=true) : WindowFit a w z q₀ := by
  simp only [fitD,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨fits_sound h.1,h.2.1,h.2.2.1,h.2.2.2⟩

def countD (a w z q₀ r₀ b u t : ℕ) :=
  DoubleCut.volume a w z q₀ r₀ 0 t-DoubleCut.volume (a-b) (w-u) (z-2) (q₀-r₀) r₀ (2*r₀) t

def totalD (a w z q₀ r₀ b u i x : ℕ) (xs : List Node) :=
  Contact.loop (fun t => countD a w z q₀ r₀ b u t*bdr u u i x xs t) (w+1)

theorem totalD_eq (ha : WindowFit a w z q₀)
    (ht : WindowFit (a-b) (w-u) (z-2) (q₀-r₀)) (hr : r₀=2 ∨ r₀=3)
    (i x : ℕ) (xs : List Node) :
    ∑ t ∈ range (w+1),incrementC a w z q₀ r₀ b u (2*r₀) t*bdr u u i x xs t =
      totalD a w z q₀ r₀ b u i x xs := by
  rw [totalD,Contact.loop_eq]
  simp_rw [incrementC,countD,DoubleCut.volume_eq ha.cap.tall hr,DoubleCut.volume_eq ht.cap.tall hr]

structure PageD (b u a w z q₀ r₀ l e c : ℕ) : Prop where
  floor : 90000000000≤cash b u
  small : b*a<2130706433
  labels : a≤l
  bound : l<1000000
  positive : 0<e
  large : WindowFit a w z q₀
  residual : WindowFit (a-b) (w-u) (z-2) (q₀-r₀)
  rule : r₀=2 ∨ r₀=3
  supply : ∃ r : ℕ → ℕ,
    (∑ t ∈ range (w+1),incrementC a w z q₀ r₀ b u (2*r₀) t*r t)≤c ∧
      ∀ t≤w,Suitable b u a w l e u t (r t) ∨ SuitableF b u a w l e u t (r t)

theorem pageD {x : ℕ} {xs : List Node}
    (h : pageTest b u a w l e i x xs=true)
    (hf₁ : fitD a w z q₀=true) (hf₂ : fitD (a-b) (w-u) (z-2) (q₀-r₀)=true)
    (hr : r₀=2 ∨ r₀=3)
    (hs : totalD a w z q₀ r₀ b u i x xs≤c) :
    PageD b u a w z q₀ r₀ l e c := by
  simp only [pageTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb,hl,hh,he,_,_⟩,hn⟩,hc⟩ := h
  have ha := fitD_sound hf₁
  have ht := fitD_sound hf₂
  refine ⟨hf,hb,hl,hh,he,ha,ht,hr,bdr u u i x xs,?_,fun t hw => Or.inl (bdr_sound he le_rfl hw hc hn)⟩
  exact (totalD_eq ha ht hr i x xs).le.trans hs

theorem pageF {x : ℕ} {xs : List Node}
    (h : pageTestF b u a w l e i x xs=true)
    (hf₁ : fitD a w z q₀=true) (hf₂ : fitD (a-b) (w-u) (z-2) (q₀-r₀)=true)
    (hr : r₀=2 ∨ r₀=3)
    (hs : totalD a w z q₀ r₀ b u i x xs≤c) :
    PageD b u a w z q₀ r₀ l e c := by
  simp only [pageTestF,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨hf,hb,hl,hh,he,_,_⟩,hn⟩,hc⟩ := h
  have ha := fitD_sound hf₁
  have ht := fitD_sound hf₂
  refine ⟨hf,hb,hl,hh,he,ha,ht,hr,bdr u u i x xs,?_,fun t hw => Or.inr (bdr_soundF he le_rfl hw hc hn)⟩
  exact (totalD_eq ha ht hr i x xs).le.trans hs

theorem heated (h : hotC a w z=true) (hf : WindowFit a w z q₀) :
    DoubleCut.BalancedC a w z q₀ (a+2*w) := by
  have hv := hotC_sound h
  simp only [hotC,decide_eq_true_eq] at h
  have hz := hf.cap.deep
  refine ⟨le_rfl,?_⟩
  rw [DoubleCut.amount,←Hinge.bill_eq (by omega)]
  exact Hinge.balanced h.1 le_rfl hf.large hf.small hf.short hv.2

def meterTestD (b u a w z q₀ r₀ m e δ : ℕ) :=
  decide (u=6 ∧ b≤a ∧ u≤w ∧ 2≤z ∧ r₀≤q₀ ∧ m≤a-b+2*(w-u)) &&
    hotC (a-b) (w-u) (z-2) &&
    Tests.check (Hinge.test a w z q₀ b r₀ m e δ) (b+u+1)

theorem meter_soundD (h : meterTestD b u a w z q₀ r₀ m e δ=true)
    (ha : WindowFit a w z q₀) (ht : WindowFit (a-b) (w-u) (z-2) (q₀-r₀)) :
    DoubleCut.MeterC b u a w z q₀ r₀ m e δ := by
  simp only [meterTestD,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨rfl,hb,hu,hz,hr,hm⟩,hg⟩,hj⟩ := h
  refine ⟨hb,hu,hz,hr,⟨_,hm,heated hg ht⟩,fun i hx => ?_⟩
  have hp := ha.cap.deep
  have hq := ht.cap.deep
  rw [DoubleCut.amount,DoubleCut.amount,←Hinge.bill_eq (by omega),←Hinge.bill_eq (by omega)]
  exact Hinge.checked (Tests.checked hj (Nat.lt_succ_of_le hx))

def GoodD (b u a w z q₀ r₀ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  debitC l a w z q₀ r₀ b u n h δ c < creditC l a w z q₀ r₀ b u n L h

theorem GoodD.linear (hp : 0<p+q)
    (hj : OnLine p q i j k) (hh : OnLine p q i' h' k')
    (hi : allowed (131071+i') i m e) (hd : allowed (131071+h') j m e)
    (hk : allowed (131071+k') k m e)
    (h₀ : GoodD b u a w z q₀ r₀ l m e δ c i i') (h₁ : GoodD b u a w z q₀ r₀ l m e δ c k k') :
    GoodD b u a w z q₀ r₀ l m e δ c j h' := by
  have ht := hj.limits ((OnLine.fixed p q 131071).add hh) hi hd hk
  have hr := ((((((ht.right (DoubleCut.count (a-b) (w-u) (z-2) (q₀-r₀))).add
    (OnLine.fixed p q (131071*DoubleCut.degree a w z q₀))).add (hh.right (DoubleCut.depth a w z q₀))).add
    (OnLine.fixed p q (262144*δ))).add (OnLine.fixed p q c)).scale (l+1)).add
    (hh.right (DoubleCut.poles a w z q₀))
  have hs := (((((ht.right (DoubleCut.count a w z q₀)).add (hj.right (DoubleCut.count (a-b) (w-u) (z-2) (q₀-r₀)))).add
    (OnLine.fixed p q (131071*DoubleCut.degree (a-b) (w-u) (z-2) (q₀-r₀)))).add
    (hh.right (DoubleCut.depth (a-b) (w-u) (z-2) (q₀-r₀)))).scale (l+1)).add (hh.right (DoubleCut.poles (a-b) (w-u) (z-2) (q₀-r₀)))
  exact hr.below.strict hs hp h₀ h₁

theorem GoodD.trapezoid (hs : allowed 131071 j m e)
    (hi : i=131071*b ∨ 132001*b≤ i) (hj : max i (132001*b)≤j)
    (h₀ : GoodD b u a w z q₀ r₀ l m e δ c i 0) (h₁ : GoodD b u a w z q₀ r₀ l m e δ c (max i (132001*b)) 930)
    (h₂ : GoodD b u a w z q₀ r₀ l m e δ c j 0) (h₃ : GoodD b u a w z q₀ r₀ l m e δ c j 930)
    (hh : h≤930) (hl : i≤L) (hr : L≤j) (hd : (131071+h)*b≤L) :
    GoodD b u a w z q₀ r₀ l m e δ c L h := by
  obtain ⟨p,q,hp,hq⟩ := weights (Nat.zero_le _) hh
  have hh₀ := (max_le hl hd)
  have hx := allowed_down hs (hh₀.trans hr) hh
  have hy := allowed_down hs le_rfl hh
  have hA := GoodD.linear hp (lower_line hh hq hi) hq
    (allowed_down hs (hl.trans hr) (by decide)) hx
    (allowed_down hs hj le_rfl) h₀ h₁
  have hB := GoodD.linear hp (OnLine.fixed p q j) hq
    (allowed_down hs le_rfl (by decide)) hy
    (allowed_down hs le_rfl le_rfl) h₂ h₃
  obtain ⟨r,s,hp,hr'⟩ := weights hh₀ hr
  exact GoodD.linear hp hr' (OnLine.fixed r s h) hx (allowed_down hs hr hh) hy hA hB

def cornerD (b u a w z q₀ r₀ l m e δ c L h : ℕ) :=
  let n := limitAt (131071+h) L m e
  decide ((l+1)*(n*fastCount (a-b) (w-u) (z-2) (q₀-r₀)+131071*fastDegree a w z q₀+h*fastDepth a w z q₀+262144*δ+c)
    +h*fastPoles a w z q₀ <
    (l+1)*(n*fastCount a w z q₀+L*fastCount (a-b) (w-u) (z-2) (q₀-r₀)+131071*fastDegree (a-b) (w-u) (z-2) (q₀-r₀)+
      h*fastDepth (a-b) (w-u) (z-2) (q₀-r₀))+h*fastPoles (a-b) (w-u) (z-2) (q₀-r₀))

theorem corner_soundD (ha : WindowFit a w z q₀) (ht : WindowFit (a-b) (w-u) (z-2) (q₀-r₀)) (hc : cornerD b u a w z q₀ r₀ l m e δ c L h=true) :
    GoodD b u a w z q₀ r₀ l m e δ c L h := by
  unfold GoodD
  dsimp only [debitC,creditC]
  rw [fastCount_eq ha.small ha.large ha.short ha.cap,
    fastCount_eq ht.small ht.large ht.short ht.cap,
    fastDepth_eq ha.small ha.large ha.short ha.cap,
    fastDepth_eq ht.small ht.large ht.short ht.cap,
    fastDegree_eq ha.small ha.large ha.short ha.cap,
    fastDegree_eq ht.small ht.large ht.short ht.cap,
    fastPoles_eq ha.small ha.large ha.short ha.cap,
    fastPoles_eq ht.small ht.large ht.short ht.cap]
  exact of_decide_eq_true hc

def Block.passesD (b u a w z q₀ r₀ l d c i : ℕ) (x : Block) :=
  let m := x.depth
  let e := x.scale
  let j := x.top
  let δ := x.charge
  decide (d≤e ∧ (i=131071*b ∨ 132001*b≤ i) ∧ max i (132001*b)≤j ∧
    e*(j+178402-131071)+j+131071*(a-b)≤m*178402) &&
    cornerD b u a w z q₀ r₀ l m e δ c i 0 && cornerD b u a w z q₀ r₀ l m e δ c (max i (132001*b)) 930 &&
    cornerD b u a w z q₀ r₀ l m e δ c j 0 && cornerD b u a w z q₀ r₀ l m e δ c j 930 &&
    meterTestD b u a w z q₀ r₀ m e δ

def FundsD (b u a w z q₀ r₀ l d c L h : ℕ) :=
  ∃ m e δ,d≤e ∧ allowed (131071+h) L m e ∧ Funded b u L h l a w z q₀ r₀ m e δ c

theorem Block.soundD {x : Block} (p : PageD b u a w z q₀ r₀ l d c)
    (hx : x.passesD b u a w z q₀ r₀ l d c i=true) (hh : h≤930) (hl : i≤L) (hr : L≤x.top)
    (hd : (131071+h)*b≤L) :
    FundsD b u a w z q₀ r₀ l d c L h := by
  rcases x with ⟨m,e,j,δ⟩
  simp only [passesD,Bool.and_eq_true,decide_eq_true_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨he,hi,hj,hk⟩,h₀⟩,h₁⟩,h₂⟩,h₃⟩,hm⟩ := hx
  change L≤j at hr
  have ha : allowed 131071 j m e := ⟨by decide,(Nat.le_add_right ..).trans hk⟩
  have hw : L+131071*(a-b)≤limitAt (131071+h) L m e := by
    have hv := Nat.mul_le_mul_left e (show L+178402-(131071+h)≤j+178402-131071 by omega)
    unfold limitAt
    omega
  exact ⟨m,e,δ,he,allowed_down ha hr hh,meter_soundD hm p.large p.residual,p.labels,hw,
    GoodD.trapezoid ha hi hj (corner_soundD p.large p.residual h₀)
      (corner_soundD p.large p.residual h₁) (corner_soundD p.large p.residual h₂)
      (corner_soundD p.large p.residual h₃) hh hl hr hd⟩

def PlanD (b u r₀ : ℕ) := ∃ a w z q₀ l d c,PageD b u a w z q₀ r₀ l d c ∧
  ∀ h L,h≤930 → (131071+h)*b≤L → L≤(b+u)*178402 → FundsD b u a w z q₀ r₀ l d c L h

def CoverageD (b u a w z q₀ r₀ l d c i j : ℕ) :=
  ∀ h L,h≤930 → (131071+h)*b≤L → i≤L → L<j → FundsD b u a w z q₀ r₀ l d c L h

def packD (b u a w z q₀ r₀ l d c j : ℕ) : ℕ → List Block → Bool
  | i,[] => decide (j≤ i)
  | i,x::xs => x.passesD b u a w z q₀ r₀ l d c i && packD b u a w z q₀ r₀ l d c j (x.top+1) xs

theorem agreeD {xs : List Block} (p : PageD b u a w z q₀ r₀ l d c)
    (hx : packD b u a w z q₀ r₀ l d c j i xs=true) : CoverageD b u a w z q₀ r₀ l d c i j := by
  induction xs generalizing i with
  | nil =>
    rw [packD,decide_eq_true_eq] at hx
    intro h L hh hd hl hr
    omega
  | cons x xs ih =>
    rw [packD,Bool.and_eq_true] at hx
    intro h L hh hd hl hr
    by_cases he : L≤x.top
    · exact x.soundD p hx.1 hh hl he hd
    exact ih hx.2 h L hh hd (by omega) hr

theorem CoverageD.join (h₀ : CoverageD b u a w z q₀ r₀ l d c i j) (h₁ : CoverageD b u a w z q₀ r₀ l d c j k) :
    CoverageD b u a w z q₀ r₀ l d c i k := by
  intro h L hh hd hl hr
  rcases lt_or_ge L j with he|he
  · exact h₀ h L hh hd hl he
  exact h₁ h L hh hd he hr

theorem assembleD (p : PageD b u a w z q₀ r₀ l d c)
    (hg : CoverageD b u a w z q₀ r₀ l d c (131071*b) ((b+u)*178402+1)) : PlanD b u r₀ := by
  refine ⟨a,w,z,q₀,l,d,c,p,fun h L hh hd hr => hg h L hh hd ?_ (Nat.lt_succ_of_le hr)⟩
  exact (Nat.mul_le_mul_right b (Nat.le_add_right ..)).trans hd


end Aster71.Swell
end
