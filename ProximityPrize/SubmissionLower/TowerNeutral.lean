import ProximityPrize.SubmissionLower.TowerStair
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Aster71.Tickets.Fourth
variable {a b c s e f v V U : ℕ}

def ceilingPay (a b c s f : ℕ) := min (gain a b c s f) (earned a b s (2*f))

theorem ceiling_upper (a b c s e f v : ℕ) :
    capGain a b c s e f v ≤ ceilingPay a b c s f := by
  rw [ceilingPay,capDisplay]
  apply le_min
  · exact (min_le_left ..).trans (gainIncrease (min_le_right ..) ..)
  · exact (min_le_right ..).trans (paidIncrease (by unfold coinCount; omega) ..)

theorem ceiling_lower (h : V ≤ ceilingPay a b c s f) (he : V ≤ 3*e)
    (hv : 2*V ≤ 3*v) : V ≤ capGain a b c s e f v := by
  have hg : V ≤ gain a b c s f := h.trans (min_le_left ..)
  have hp : V ≤ earned a b s (2*f) := h.trans (min_le_right ..)
  simp only [gain,limit,le_min_iff] at hg
  simp only [earned,le_min_iff] at hp
  rw [capDisplay]
  apply le_min
  · simp only [gain,limit,le_min_iff]
    refine ⟨⟨by omega,by omega⟩,⟨⟨by omega,by omega⟩,by omega,by omega⟩,by omega,by omega⟩
  · rw [coinCount,paidMeet,paidMeet]
    simp only [earned,le_min_iff]
    refine ⟨⟨by omega,by omega,by omega⟩,⟨by omega,by omega,by omega⟩,
      by omega,by omega,by omega⟩

theorem ceiling_eq (he : min U (3*s) ≤ 3*e) (hv : 2*min U (3*s) ≤ 3*v) :
    U - capGain a b c s e f v = U - ceilingPay a b c s f := by
  let V := min U (ceilingPay a b c s f)
  have hs : ceilingPay a b c s f ≤ 3*s :=
    (min_le_left ..).trans ((min_le_right ..).trans
      ((min_le_left ..).trans ((min_le_left ..).trans (min_le_left ..))))
  have ht : V ≤ min U (3*s) := by unfold V;omega
  have hh : V ≤ capGain a b c s e f v :=
    ceiling_lower (min_le_right ..) (ht.trans he) (by omega)
  have h' := ceiling_upper a b c s e f v
  unfold V at hh
  omega
end Aster71.Tickets.Fourth

namespace Aster71.Bevel.Tilt
open Aster71.Contact Finset
open scoped Classical
variable {a w m z p R y t : ℕ} {x : Shape}

structure Wide (a w m y z R : ℕ) : Prop where
  slope : 2*w ≤ a
  edge : 2*y ≤ w
  cap : y ≤ R
  near : R ≤ 2*z+1
  gap : m+w+y+2 ≤ a+2*R

def common (w p m t : ℕ) (x : Shape) := m-x 0-
  Tickets.Fourth.ceilingPay (x 0-t) (x 1) (x 2) (w-(x 1+2*x 2+3*x 3)) (p-(x 2+x 3))

theorem commonFee (h : Wide a w m y z R) (hw : ord x ≤ w)
    (hb : a-x.degree+(x 2+2*x 3)<y) (ht : t ≤ x 0) :
    Tickets.Fourth.fee w z p R (m-t) (x 0-t) (x 1) (x 2) (x 3) = common w p m t x := by
  have hh := deg_eq x
  rw [ord_eq] at hw
  have hz := h.near
  have hc := h.cap
  have hg := h.gap
  let s := w-(x 1+2*x 2+3*x 3)
  have he : min (m-x 0) (3*s) ≤ 3*(z-x 3) := by unfold s;omega
  have hv : 2*min (m-x 0) (3*s) ≤ 3*(R-(x 2+2*x 3)) := by unfold s;omega
  unfold Tickets.Fourth.fee Tickets.Fourth.saved common
  rw [←Nat.sub_sub,show m-t-(x 0-t) = m-x 0 by omega]
  exact Tickets.Fourth.ceiling_eq he hv

theorem paidOffset {a b c d n L : ℕ} (hn : n = a+b+c+d) (ht : n+(b+c+d) ≤ L) :
    offset L n ≤ a := by unfold offset; omega

theorem commonPaid (h : Wide a w m y z R) (hx : x ∈ physical a w z p R)
    (hb : a-x.degree+(x 2+2*x 3)<y) :
    paid a w z p R y m x =
      if x.degree+(x 1+x 2+x 3) ≤ a+w-y then common w p m (offset (a+w-y) x.degree) x else 0 := by
  obtain ⟨ht,hr⟩ := mem_filter.mp hx
  obtain ⟨ha,hw,hz,hp⟩ := Hinge.inside.mp ht
  have hh := deg_eq x
  unfold paid charge
  simp only [tile,ha,hw,hz,hp,hr,true_and]
  split
  · rename_i htop
    exact commonFee h hw hb (paidOffset hh htop)
  rfl

theorem wideOff (h₁ : 2*w ≤ a) (h₂ : 2*y ≤ w) (hx₀ : x ∈ physical a w z p R)
    (he : y ≤ a-x.degree+(x 2+2*x 3)) :
    released w z p R m x = paid a w z p R y m x := by
  obtain ⟨hx,hc⟩ := mem_filter.mp hx₀
  obtain ⟨ha,hw,hd,hp⟩ := Hinge.inside.mp hx
  have hh := deg_eq x
  rw [ord_eq] at hw
  have ht : x ∈ tiles a w z p R (a+w-y) := by
    exact tile.mpr ⟨ha,(Hinge.inside.mp hx).2.1,hd,hp,hc,by omega⟩
  by_cases ho : offset (a+w-y) x.degree = 0
  · simp only [paid,if_pos ht,charge,released,ho,Nat.sub_zero]
  unfold offset at ho
  let t := offset (a+w-y) x.degree
  let v := w-(x 1+2*x 2+3*x 3)
  have hv : v ≤ x 0-t := by unfold v t offset;omega
  rw [paid,if_pos ht,released,charge]
  dsimp only [Tickets.Fourth.fee,Tickets.Fourth.saved]
  rw [tall_gain (show v ≤ x 0 by omega),tall_gain hv]
  generalize Tickets.Fourth.capGain v (x 1) (x 2) v (z-x 3) (p-(x 2+x 3)) (R-(x 2+2*x 3)) = g
  have ha' : t ≤ x 0 := by unfold t offset;omega
  change m-(x 0+_) = m-t-(x 0-t+_)
  omega

theorem wideSum (a w z p R y m : ℕ) :
    (∑ x ∈ physical a w z p R,paid a w z p R y m x) = bill a w z p R (a+w-y) m := by
  have hs : tiles a w z p R (a+w-y) ⊆ physical a w z p R := by
    intro x hx
    obtain ⟨ha,hw,hd,hp,hr,_⟩ := tile.mp hx
    exact mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,hd,hp⟩,hr⟩
  rw [←sum_subset hs (f:=paid a w z p R y m) (fun x _ hx => by rw [paid,if_neg hx])]
  exact sum_congr rfl fun x hx => by rw [paid,if_pos hx]

theorem ample (ha : 2*w ≤ a) (p z m R : ℕ) : flat a w z p R m = bill a w z p R (a+w) m := by
  rw [flat,←Nat.sub_zero (a+w),←wideSum]
  exact sum_congr rfl fun x hx => wideOff (y:=0) ha (Nat.zero_le w) hx (Nat.zero_le _)

theorem wideBalance {zBound T : ℕ} (h₀ : Wide a w m y z R) (h₁ : Wide a w m y zBound T)
    (hz : z ≤ zBound) (hr : R ≤ T) (p : ℕ) :
    bill a w zBound p T (a+w) m + bill a w z p R (a+w-y) m =
    bill a w z p R (a+w) m + bill a w zBound p T (a+w-y) m := by
  rw [←ample h₀.slope,←ample h₀.slope,←wideSum,←wideSum,flat,flat]
  have hs : physical a w z p R ⊆ physical a w zBound p T := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hw,hd,hp⟩ := Hinge.inside.mp hx
    exact mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,hd.trans hz,hp⟩,he.trans hr⟩
  have h₃ : ∀ x ∈ physical a w zBound p T \ physical a w z p R,
      released w zBound p T m x = paid a w zBound p T y m x := by
    intro x hx
    obtain ⟨hx,hn⟩ := mem_sdiff.mp hx
    apply wideOff h₁.slope h₁.edge hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hw,hd,hp⟩ := Hinge.inside.mp hx
    have ht := h₀.cap
    have hnear := h₀.near
    by_contra h
    apply hn
    exact mem_filter.mpr ⟨Hinge.inside.mpr ⟨ha,hw,by omega,hp⟩,by omega⟩
  have h₄ : ∀ x ∈ physical a w z p R,
      released w zBound p T m x + paid a w z p R y m x =
      released w z p R m x + paid a w zBound p T y m x := by
    intro x hx
    have hx' := hs hx
    by_cases hb : a-x.degree+(x 2+2*x 3)<y
    · have hw := (Hinge.inside.mp (mem_filter.mp hx).1).2.1
      rw [commonPaid h₀ hx hb,commonPaid h₁ hx' hb]
      have hu (zBound T : ℕ) (h : Wide a w m y zBound T) :
          released w zBound p T m x = common w p m 0 x := by
        simpa only [Nat.sub_zero,released] using
          (commonFee (p:=p) h hw hb (Nat.zero_le (x 0)))
      rw [hu zBound T h₁,hu z R h₀]
    rw [wideOff h₁.slope h₁.edge hx' (by omega),wideOff h₀.slope h₀.edge hx (by omega),add_comm]
  rw [←sum_sdiff hs (f:=released w zBound p T m),←sum_sdiff hs (f:=paid a w zBound p T y m)]
  rw [sum_congr rfl h₃,add_assoc,←sum_add_distrib,sum_congr rfl h₄,sum_add_distrib]
  exact Nat.add_left_comm _ _ _
end Aster71.Bevel.Tilt

namespace Aster71.Bevel.Tilt.Stair
theorem neutralSolve {a b c d e h i m n u : ℕ} (hs : a+b = c+d) (hb : h+b = i+d)
    (hx : h=m+u) (hy : i=n+u) (he : c+m=e+n) : a=e := by omega
end Aster71.Bevel.Tilt.Stair

namespace Aster71.Bevel.Tilt.Stair
theorem adjustSolve (cutFrame cutNext : Cuts) (z p r zBound R : ℕ)
    (hz : cutFrame.zBound ≤ z) (hp : p ≤ cutFrame.p) (hr : cutFrame.R ≤ r) (hn : r ≤ 2*z+1)
    (hY : cutNext = plus cutFrame z p r hz hp hr hn) (hZ : cutFrame.zBound = zBound) (hR : cutFrame.R = R)
    {n w y m a b c d v : ℕ} (hL : Wide n w m y zBound R) (hU : Wide n w m y z r)
    (h₀ : bill n w cutFrame (n+w-y) m = a) (h₁ : Tilt.bill n w z p r (n+w) m = b+v)
    (h₂ : Tilt.bill n w zBound p R (n+w) m = c+v) (h₃ : a+b=d+c) :
    bill n w cutNext (n+w-y) m = d := by
  subst cutNext zBound R
  have h := billStep n w (n+w-y) m cutFrame z p r hz hp hr hn
  rw [h₀] at h
  exact neutralSolve h (wideBalance hL hU hz hr p) h₁ h₂ h₃
end Aster71.Bevel.Tilt.Stair

end
