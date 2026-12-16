import ProximityPrize.SubmissionBinaryLower.AlphaApply43
import ProximityPrize.SubmissionBinaryLower.EDNative47
namespace ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
open FifthJet.Trial

def Rate47 (a : ℤ) : Prop := a=0 ∨ a=2 ∨ a=3
def oneED47 (a : ℤ) : ℤ := if a=0 then -28 else -42-a
def dSpec47 (a : ℤ) : Spec :=
  ⟨-84,0,0,-28,oneED47 a,-56,14-a,84,-84,-84,-84,-42-a,-28,0,0,-84,-28,false,84,28⟩

def Blend47 (a m z b ν y : ℤ) : Prop :=
  ∃ w d : ℤ, y=(14-a)*w+a*d ∧ HigherE45 .psi m b ν w ∧
   (m=0 → 0< z → min 0 b≤ w) ∧ w-w%2≤ d ∧ (a=0 → w%2=0) ∧ (a≠0 → m=1 → b=7 → 0≤ d)
variable {a m b ν y z H G L h K r w : ℤ}

private theorem normalize47 (ra : Rate47 a) (ed : Blend47 a m z b ν y) :
    (-84+14*min 0 b-a ≤ y) ∧ (0≤ b → -84≤ y) ∧
    (m=0 → 0< z → 0≤ b → 0≤ y) ∧ (m=0 → b=0 → 0≤ y) ∧
    (m=0 → b= -1 → -28≤ y) ∧ (m=0 → b=1 → oneED47 a≤ y) ∧
    (∀ n : ℤ, n≤ -2 → n≤ b → (14+a)*n-(84-2*a)≤ y) ∧
    (m=1 → b=7 → -84+6*a≤ y) := by
  obtain ⟨W,d,rfl,h,pole,dl,flat,seven⟩ := ed
  have P := psiInfo h.1 pole
  have lo : -6 + min 0 b ≤ W := by simpa [psiSpec] using P.floor
  have plain := P.plain
  have lt : m=0 → b= -1 → -2≤ W := P.left
  have rt : m=0 → b=1 → -3≤ W := P.right
  clear h P
  rcases ra with rfl|rfl|rfl <;> simp only [oneED47, ite_true, ite_false, zero_ne_one,
    ne_eq, not_true_eq_false, zero_mul, mul_zero] <;> refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩
  all_goals first | omega | (intro x; intro t; have := pole x t; omega) | (intro n; omega)

theorem sevenED47 (ra : Rate47 a) (ed : Blend47 a m z b ν y)
    (mm : m=1) (bb : b=7) : -84+6*a ≤ y := (normalize47 ra ed).2.2.2.2.2.2.2 mm bb

theorem edInfo47 (ra : Rate47 a) (hm : 1≤ m) (hb : 0≤ b)
    (p : Blend47 a m z b ν y) : Info (dSpec47 a) m b ν y z := by
  have floor := (normalize47 ra p).2.1 hb
  obtain ⟨W,d,rfl,h,pole,dl,flat,seven⟩ := p
  have P := psiInfo h.1 pole
  have mm : 2≤ m → -2≤ W := fun m2 => P.mult m2 hb
  have nn : 2≤ m → b=0 → 0<ν → -2+2*ν≤ W := P.mn
  have n1 : m=1 → b=0 → 1≤ν → -4≤ W := P.n1
  have n2 : m=1 → b=0 → 2≤ν → 1≤ W := fun x z => (h.2.2.1 rfl x z).1
  have n3 : m=1 → b=0 → 3≤ν → 6≤ W := fun x z => (h.2.2.1 rfl x z).2
  have m3 : m=1 → b=3 → -3≤ W := fun x => (h.2.1 rfl x).2
  have m4 : m=1 → b=4 → -2≤ W := P.m4
  have m5 : m=1 → b=5 → 0≤ W := P.m5
  have m6 : m=1 → b=6 → 0≤ W := fun x => (h.2.1 rfl x).1
  let y := (14-a)*W+a*d
  have E (k : ℤ) (le : k≤ W) (ev : k%2=0) : 14*k≤ y := by
    unfold y; clear * - dl le ev ra
    rcases ra with rfl|rfl|rfl <;> omega
  have O (k : ℤ) (le : k≤ W) : 14*k-a≤ y := by
    unfold y; clear * - dl le ra
    rcases ra with rfl|rfl|rfl <;> omega
  refine ⟨?_,fun a _ => ?_,?_,?_,?_,?_,fun a b c => ?_,fun a b c => ?_,
    fun a b c => ?_,fun _ _ => floor,fun _ _ => floor,fun _ _ => floor,
    fun a b => ?_,fun a b => ?_,fun a b => ?_,fun a b => ⟨?_,rfl⟩,
    fun _ _ => floor,Or.inl rfl,fun a b c => ?_,fun a b c => ?_⟩
  · simpa only [dSpec47,zero_mul,add_zero] using floor
  · exact E (-2) (mm a) (by decide)
  · intro l;omega
  · intro l;omega
  · intro l;omega
  · intro l;omega
  · exact E (-4) (n1 a b c) (by decide)
  · exact O 1 (n2 a b c)
  · exact E 6 (n3 a b (by omega)) (by decide)
  · exact O (-3) (m3 a b)
  · exact E (-2) (m4 a b) (by decide)
  · exact E 0 (m5 a b) (by decide)
  · exact E 0 (m6 a b) (by decide)
  · have := E (-2+2*ν) (nn a b c) (by omega)
    simp only [dSpec47]
    unfold y at this
    linarith only [this]
  · exact E 6 (n3 a b c) (by decide)

def ZeroED47 (a H t L xT yT : ℤ) : Prop :=
  (t=0 ∧ 0≤ L ∧ 0≤ xT ∧ 0≤ yT) ∨ (4*t=H ∧ oneED47 a*H≤ yT) ∨
  (2*H≤4*t ∧ -84*H≤ yT) ∨
  (4*t= -H ∧ -H≤ xT ∧ -28*H≤ yT) ∨ (4*t= -H ∧ 0≤ yT) ∨
  (4*t≤ -2*H ∧ (14+a)*(4*t)-(84-2*a)*H≤ yT)

theorem zeroED47 (a t : ℤ) (ra : Rate47 a) (hH : 16≤ H) (hz : 0≤ z) (hd : H∣z) (hb : H*b=4*(z+t))
    (hL0 : b%2=0 → 0 ≤ L) (hh4 : 4∣b → 0≤ h) (hp : b= -1 → -1≤ h)
    (p : Blend47 a (0/H) z b 0 y) : ZeroED47 a H t L (H*h) (H*y) := by
  rw [Int.zero_ediv] at p
  obtain ⟨_,lo,pole,plain,lt,rt,long,_⟩ := normalize47 ra p
  obtain ⟨s,hs⟩ := hd
  let u := b-4*s
  have hn : 0≤ s := by by_contra! h; nlinarith only [h,hH,hs,hz]
  have hu : 4*t=H*u := by unfold u; linarith only [hs,hb]
  have zero : z=0 → s=0 := fun h => (mul_eq_zero.mp (by omega : H*s=0)).resolve_left (by omega)
  have one : 0< z → 1≤ s := by intro h; by_contra! ht; rw [show s=0 by omega,mul_zero] at hs;omega
  have nn : 0≤ H := by omega
  have types : u≤ -2 ∨ u= -1 ∨ u=0 ∨ u=1 ∨ 2≤ u := by omega
  unfold ZeroED47
  rcases types with hu'|hu'|hu'|hu'|hu'
  · refine .inr (.inr (.inr (.inr (.inr ⟨by nlinarith only [hu,hu',hH],?_⟩))))
    have l := mul_le_mul_of_nonneg_left (long u hu' (by unfold u;omega)) nn
    rw [hu]
    linarith only [l]
  · rw [hu',mul_neg_one] at hu
    by_cases h0 : z=0
    · have he : b= -1 := by have := zero h0; unfold u at hu';omega
      have : -H≤ H*h := by nlinarith only [hp he,hH]
      have : -28*H≤ H*y := by nlinarith only [lt rfl he,hH]
      omega
    have := mul_nonneg nn (pole rfl (by omega) (by have := one (by omega);unfold u at hu';omega))
    omega
  · rw [hu',mul_zero] at hu
    have d4 : 4∣b := ⟨s,by unfold u at hu'; omega⟩
    have l := hL0 (by omega)
    have x : 0≤ H*h := mul_nonneg nn (hh4 d4)
    have yy : 0≤ y := by
      by_cases h0 : z=0
      · exact plain rfl (by have := zero h0; unfold u at hu';omega)
      exact pole rfl (by omega) (by unfold u at hu';omega)
    have := mul_nonneg nn yy
    omega
  · rw [hu',mul_one] at hu
    have yy : oneED47 a≤ y := by
      by_cases h0 : z=0
      · exact rt rfl (by have := zero h0; unfold u at hu';omega)
      have := pole rfl (by omega) (by unfold u at hu';omega)
      unfold oneED47; rcases ra with rfl|rfl|rfl <;> split <;> omega
    exact .inr (.inl ⟨hu, by nlinarith only [yy,nn]⟩)
  · have := lo (by unfold u at hu';omega)
    have : -84*H≤ H*y := by nlinarith only [this,nn]
    have : 2*H≤4*t := by nlinarith only [hu,hu',hH]
    omega

def FarED47 (a H t yT : ℤ) : Prop :=
  (4*t≤ -H ∧ 14*(4*t)-(84+a)*H≤ yT) ∨ (0≤4*t ∧ -84*H≤ yT)

theorem farED47 {t : ℤ} (ra : Rate47 a) (hH : 16≤ H) (hb : H*b=4*t)
    (p : Blend47 a m z b 0 y) : FarED47 a H t (H*y) := by
  obtain ⟨lo,hi,_⟩ := normalize47 ra p
  by_cases hn : b≤ -1
  · rw [min_eq_right (by omega : b≤0)] at lo
    exact .inl ⟨by nlinarith only [hH,hb,hn],by nlinarith only [hH,hb,lo]⟩
  · have hh := hi (by omega)
    exact .inr ⟨by nlinarith only [hH,hb,show 0≤ b by omega],by nlinarith only [hH,hh]⟩

end ProximityPrize.SubmissionBinaryLower.B6430Wall1R.Point39
