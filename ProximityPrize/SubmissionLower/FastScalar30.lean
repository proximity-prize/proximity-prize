import ProximityPrize.SubmissionLower.FastScalar30A
set_option linter.all false
/- TowerNeutral -/
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Az.Tickets.Fourth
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
end Az.Tickets.Fourth

namespace Az.Bevel.Tilt
open Az.Contact Finset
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
end Az.Bevel.Tilt

namespace Az.Bevel.Tilt.Stair
theorem neutralSolve {a b c d e h i m n u : ℕ} (hs : a+b = c+d) (hb : h+b = i+d)
    (hx : h=m+u) (hy : i=n+u) (he : c+m=e+n) : a=e := by omega
end Az.Bevel.Tilt.Stair

namespace Az.Bevel.Tilt.Stair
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
end Az.Bevel.Tilt.Stair

end
end

/- TowerFork -/
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Az.Bevel.Tilt.Stair
open Az.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]
def cutSeed0 : Cuts := base 25 49 50 (by decide)
def cutSeed1 : Cuts := plus cutSeed0 26 48 52 (by decide) (by decide) (by decide) (by decide)
def cutSeed2 : Cuts := plus cutSeed1 26 47 53 (by decide) (by decide) (by decide) (by decide)
def cutSeed3 : Cuts := plus cutSeed2 27 46 54 (by decide) (by decide) (by decide) (by decide)
def cutSeed4 : Cuts := plus cutSeed3 27 45 55 (by decide) (by decide) (by decide) (by decide)
def cutSeed : Cuts := plus cutSeed4 30 44 61 (by decide) (by decide) (by decide) (by decide)
def cutLeft0 : Cuts := base 20 39 40 (by decide)
def cutLeft1 : Cuts := plus cutLeft0 21 38 42 (by decide) (by decide) (by decide) (by decide)
def cutLeft2 : Cuts := plus cutLeft1 21 37 43 (by decide) (by decide) (by decide) (by decide)
def cutLeft3 : Cuts := plus cutLeft2 22 36 44 (by decide) (by decide) (by decide) (by decide)
def cutLeft4 : Cuts := plus cutLeft3 22 35 45 (by decide) (by decide) (by decide) (by decide)
def cutLeft : Cuts := plus cutLeft4 24 34 49 (by decide) (by decide) (by decide) (by decide)
def cutRight0 : Cuts := base 19 38 38 (by decide)
def cutRight1 : Cuts := plus cutRight0 20 37 40 (by decide) (by decide) (by decide) (by decide)
def cutRight2 : Cuts := plus cutRight1 20 36 41 (by decide) (by decide) (by decide) (by decide)
def cutRight3 : Cuts := plus cutRight2 21 35 42 (by decide) (by decide) (by decide) (by decide)
def cutRight4 : Cuts := plus cutRight3 21 34 43 (by decide) (by decide) (by decide) (by decide)
def cutRight : Cuts := plus cutRight4 23 33 47 (by decide) (by decide) (by decide) (by decide)
def Regular (S : Cuts) := ∀ w m t a b c d, S.ask w (m-t) a b c d = S.ask w m a b c d - t
theorem regularBase {z p r : ℕ} {hr : r ≤ 2*z+1} : Regular (base z p r hr) := by
  intro w m t a b c d
  simp only [base,Tickets.Fourth.fee]
  omega
theorem regularPlus {S : Cuts} {z p r : ℕ} {hz : S.zBound ≤ z} {hp : p ≤ S.p}
    {hr : S.R ≤ r} {hn : r ≤ 2*z+1} (h : Regular S) : Regular (plus S z p r hz hp hr hn) := by
  intro w m t a b c d
  have he := h w m t a b c d
  simp only [plus,he,Tickets.Fourth.fee]
  split_ifs <;> omega
theorem regularEarly {S : Cuts} (h : Regular S) (w L m t : ℕ) (x : Shape) :
    min t (charge w S L m x) + charge w S L (m-t) x = charge w S L m x := by
  unfold charge fee
  dsimp only
  rw [show m-t-offset L x.degree = m-offset L x.degree-t by omega,
    h w (m-offset L x.degree) t (x 0-offset L x.degree) (x 1) (x 2) (x 3)]
  exact (show ∀ n : ℕ, min t n + (n-t) = n by intro n; omega) _

theorem rightRegular : Regular cutRight := by
  unfold cutRight cutRight4 cutRight3 cutRight2 cutRight1 cutRight0
  exact regularPlus (regularPlus (regularPlus (regularPlus (regularPlus regularBase))))
theorem rightCovered {c d i j : ℕ} (hc : pass cutRight c d)
    (h₁ : i+j ≤ c+d+1) (h₂ : j ≤ d+1) (h₃ : i+2*j ≤ c+2*d+2) :
    pass cutLeft i j := by
  simp only [pass,cutLeft0,cutLeft1,cutLeft2,cutLeft3,cutLeft4,cutLeft,cutRight0,cutRight1,cutRight2,cutRight3,cutRight4,cutRight,base,plus,ringBox] at hc ⊢
  omega

end Az.Bevel.Tilt.Stair
end
end

/- TowerQuadSeed -/
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Az.Bevel.Tilt.Stair
open Az.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem SeedVolumeBox0 : Tilt.volume 251 109 25 49 50 314 132078 (186*178324-0) = 94012225350600 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox1 : Tilt.volume 251 109 26 48 52 314 132078 (186*178324-0) = 96712237261254 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox2 : Tilt.volume 251 109 25 48 50 314 132078 (186*178324-0) = 93953042972736 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox3 : Tilt.volume 251 109 26 47 53 314 132078 (186*178324-0) = 97735695623904 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox4 : Tilt.volume 251 109 26 47 52 314 132078 (186*178324-0) = 96556779604644 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox5 : Tilt.volume 251 109 27 46 54 314 132078 (186*178324-0) = 98600792393004 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox6 : Tilt.volume 251 109 26 46 53 314 132078 (186*178324-0) = 97498876333014 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox7 : Tilt.volume 251 109 27 45 55 314 132078 (186*178324-0) = 99215628369540 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox8 : Tilt.volume 251 109 27 45 54 314 132078 (186*178324-0) = 98271484576944 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox9 : Tilt.volume 251 109 30 44 61 314 132078 (186*178324-0) = 102760580116026 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeBox10 : Tilt.volume 251 109 27 44 55 314 132078 (186*178324-0) = 98782591896516 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem SeedVolumeRun0 : volume 251 109 cutSeed0 314 132078 (186*178324-0) = 94012225350600 := by
  rw [cutSeed0,volumeBase,SeedVolumeBox0]

theorem SeedVolumeRun1 : volume 251 109 cutSeed1 314 132078 (186*178324-0) = 96771419639118 := by
  exact volumeSolve cutSeed0 cutSeed1 26 48 52 25 50
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun0 SeedVolumeBox1 SeedVolumeBox2 (by decide +kernel)

theorem SeedVolumeRun2 : volume 251 109 cutSeed2 314 132078 (186*178324-0) = 97950335658378 := by
  exact volumeSolve cutSeed1 cutSeed2 26 47 53 26 52
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun1 SeedVolumeBox3 SeedVolumeBox4 (by decide +kernel)

theorem SeedVolumeRun3 : volume 251 109 cutSeed3 314 132078 (186*178324-0) = 99052251718368 := by
  exact volumeSolve cutSeed2 cutSeed3 27 46 54 26 53
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun2 SeedVolumeBox5 SeedVolumeBox6 (by decide +kernel)

theorem SeedVolumeRun4 : volume 251 109 cutSeed4 314 132078 (186*178324-0) = 99996395510964 := by
  exact volumeSolve cutSeed3 cutSeed4 27 45 55 27 54
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun3 SeedVolumeBox7 SeedVolumeBox8 (by decide +kernel)

theorem SeedVolume : volume 251 109 cutSeed 314 132078 (186*178324-0) = 103974383730474 := by
  exact volumeSolve cutSeed4 cutSeed 30 44 61 27 55
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedVolumeRun4 SeedVolumeBox9 SeedVolumeBox10 (by decide +kernel)

theorem SeedFee186Box0 : Tilt.bill 251 109 25 49 50 314 186 = 359076253 := by
  have hg : Guards 251 109 25 49 50 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 25 49 50 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=359076253) (C:=34481010) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box1 : Tilt.bill 251 109 26 48 52 314 186 = 369198521 := by
  have hg : Guards 251 109 26 48 52 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 48 52 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=369198521) (C:=26567350) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box2 : Tilt.bill 251 109 25 48 50 314 186 = 358851383 := by
  have hg : Guards 251 109 25 48 50 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 25 48 50 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=358851383) (C:=33922760) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box3 : Tilt.bill 251 109 26 47 53 314 186 = 373039861 := by
  have hg : Guards 251 109 26 47 53 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 47 53 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=373039861) (C:=21673735) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box4 : Tilt.bill 251 109 26 47 52 314 186 = 368609521 := by
  have hg : Guards 251 109 26 47 52 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 47 52 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=368609521) (C:=26104075) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box5 : Tilt.bill 251 109 27 46 54 314 186 = 376291788 := by
  have hg : Guards 251 109 27 46 54 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 46 54 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=376291788) (C:=19552595) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box6 : Tilt.bill 251 109 26 46 53 314 186 = 372146143 := by
  have hg : Guards 251 109 26 46 53 46 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 26 46 53 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=372146143) (C:=21206365) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-46 = 314 from rfl] at hbill
  exact hbill

theorem SeedFee186Box7 : Tilt.bill 251 109 27 45 55 360 186 = 379378690 + Hinge.correction 251 109 45 186 := by
  have hg : Guards 251 109 27 45 55 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 45 55 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=379378690) (C:=15523302) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box8 : Tilt.bill 251 109 27 45 54 360 186 = 375820952 + Hinge.correction 251 109 45 186 := by
  have hg : Guards 251 109 27 45 54 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 45 54 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=375820952) (C:=19081040) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box9 : Tilt.bill 251 109 30 44 61 360 186 = 392827678 + Hinge.correction 251 109 44 186 := by
  have hg : Guards 251 109 30 44 61 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 30 44 61 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=392827678) (C:=4869393) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Box10 : Tilt.bill 251 109 27 44 55 360 186 = 377755640 + Hinge.correction 251 109 44 186 := by
  have hg : Guards 251 109 27 44 55 0 186 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 251 109 27 44 55 186 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=377755640) (C:=15047472) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 251+109-0 = 360 from rfl] at hbill
  exact hbill


theorem SeedFee186Run0 : bill 251 109 cutSeed0 314 186 = 359076253 := by
  rw [cutSeed0,billBase,SeedFee186Box0]

theorem SeedFee186Run1 : bill 251 109 cutSeed1 314 186 = 369423391 := by
  exact billSolve cutSeed0 cutSeed1 26 48 52 25 50
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run0 SeedFee186Box1 SeedFee186Box2 (by decide +kernel)

theorem SeedFee186Run2 : bill 251 109 cutSeed2 314 186 = 373853731 := by
  exact billSolve cutSeed1 cutSeed2 26 47 53 26 52
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run1 SeedFee186Box3 SeedFee186Box4 (by decide +kernel)

theorem SeedFee186Run3 : bill 251 109 cutSeed3 314 186 = 377999376 := by
  exact billSolve cutSeed2 cutSeed3 27 46 54 26 53
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    SeedFee186Run2 SeedFee186Box5 SeedFee186Box6 (by decide +kernel)

theorem SeedFee186Run4 : bill 251 109 cutSeed4 314 186 = 381557114 := by
  exact adjustSolve cutSeed3 cutSeed4 27 45 55 27 54
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=251) (w:=109) (y:=46) (m:=186)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    SeedFee186Run3 SeedFee186Box7 SeedFee186Box8 (by decide +kernel)

theorem SeedFee186 : bill 251 109 cutSeed 314 186 = 396629152 := by
  exact adjustSolve cutSeed4 cutSeed 30 44 61 27 55
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=251) (w:=109) (y:=46) (m:=186)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    SeedFee186Run4 SeedFee186Box9 SeedFee186Box10 (by decide +kernel)

end Az.Bevel.Tilt.Stair
end
end

/- TowerQuadLeft -/
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Az.Bevel.Tilt.Stair
open Az.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem LeftVolumeBox0 : Tilt.volume 198 87 20 39 40 249 132078 (147*178324-0) = 30556211302860 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox1 : Tilt.volume 198 87 21 38 42 249 132078 (147*178324-0) = 31591292329866 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox2 : Tilt.volume 198 87 20 38 40 249 132078 (147*178324-0) = 30525780778014 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox3 : Tilt.volume 198 87 21 37 43 249 132078 (147*178324-0) = 31945654149276 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox4 : Tilt.volume 198 87 21 37 42 249 132078 (147*178324-0) = 31510523099076 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox5 : Tilt.volume 198 87 22 36 44 249 132078 (147*178324-0) = 32218660683672 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox6 : Tilt.volume 198 87 21 36 43 249 132078 (147*178324-0) = 31820589746862 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox7 : Tilt.volume 198 87 22 35 45 249 132078 (147*178324-0) = 32365745044986 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox8 : Tilt.volume 198 87 22 35 44 249 132078 (147*178324-0) = 32042318009964 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox9 : Tilt.volume 198 87 24 34 49 249 132078 (147*178324-0) = 33049511462862 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeBox10 : Tilt.volume 198 87 22 34 45 249 132078 (147*178324-0) = 32131050868644 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem LeftVolumeRun0 : volume 198 87 cutLeft0 249 132078 (147*178324-0) = 30556211302860 := by
  rw [cutLeft0,volumeBase,LeftVolumeBox0]

theorem LeftVolumeRun1 : volume 198 87 cutLeft1 249 132078 (147*178324-0) = 31621722854712 := by
  exact volumeSolve cutLeft0 cutLeft1 21 38 42 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun0 LeftVolumeBox1 LeftVolumeBox2 (by decide +kernel)

theorem LeftVolumeRun2 : volume 198 87 cutLeft2 249 132078 (147*178324-0) = 32056853904912 := by
  exact volumeSolve cutLeft1 cutLeft2 21 37 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun1 LeftVolumeBox3 LeftVolumeBox4 (by decide +kernel)

theorem LeftVolumeRun3 : volume 198 87 cutLeft3 249 132078 (147*178324-0) = 32454924841722 := by
  exact volumeSolve cutLeft2 cutLeft3 22 36 44 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun2 LeftVolumeBox5 LeftVolumeBox6 (by decide +kernel)

theorem LeftVolumeRun4 : volume 198 87 cutLeft4 249 132078 (147*178324-0) = 32778351876744 := by
  exact volumeSolve cutLeft3 cutLeft4 22 35 45 22 44
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun3 LeftVolumeBox7 LeftVolumeBox8 (by decide +kernel)

theorem LeftVolume : volume 198 87 cutLeft 249 132078 (147*178324-0) = 33696812470962 := by
  exact volumeSolve cutLeft4 cutLeft 24 34 49 22 45
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftVolumeRun4 LeftVolumeBox9 LeftVolumeBox10 (by decide +kernel)

theorem LeftFee147Box0 : Tilt.bill 198 87 20 39 40 249 147 = 116912667 := by
  have hg : Guards 198 87 20 39 40 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 20 39 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=116912667) (C:=10886365) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box1 : Tilt.bill 198 87 21 38 42 249 147 = 120798383 := by
  have hg : Guards 198 87 21 38 42 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 38 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=120798383) (C:=7817654) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box2 : Tilt.bill 198 87 20 38 40 249 147 = 116796942 := by
  have hg : Guards 198 87 20 38 40 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 20 38 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=116796942) (C:=10658065) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box3 : Tilt.bill 198 87 21 37 43 249 147 = 122130947 := by
  have hg : Guards 198 87 21 37 43 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 37 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=122130947) (C:=5998292) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box4 : Tilt.bill 198 87 21 37 42 249 147 = 120492353 := by
  have hg : Guards 198 87 21 37 42 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 37 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=120492353) (C:=7636886) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box5 : Tilt.bill 198 87 22 36 44 249 147 = 123160577 := by
  have hg : Guards 198 87 22 36 44 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 36 44 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=123160577) (C:=5229229) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box6 : Tilt.bill 198 87 21 36 43 249 147 = 121659406 := by
  have hg : Guards 198 87 21 36 43 36 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 21 36 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=121659406) (C:=5815508) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-36 = 249 from rfl] at hbill
  exact hbill

theorem LeftFee147Box7 : Tilt.bill 198 87 22 35 45 285 147 = 123978787 + Hinge.correction 198 87 35 147 := by
  have hg : Guards 198 87 22 35 45 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 35 45 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=123978787) (C:=3822060) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box8 : Tilt.bill 198 87 22 35 44 285 147 = 122756474 + Hinge.correction 198 87 35 147 := by
  have hg : Guards 198 87 22 35 44 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 35 44 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=122756474) (C:=5044373) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box9 : Tilt.bill 198 87 24 34 49 285 147 = 126589372 + Hinge.correction 198 87 34 147 := by
  have hg : Guards 198 87 24 34 49 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 24 34 49 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=126589372) (C:=1354780) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Box10 : Tilt.bill 198 87 22 34 45 285 147 = 123100954 + Hinge.correction 198 87 34 147 := by
  have hg : Guards 198 87 22 34 45 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 198 87 22 34 45 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=123100954) (C:=3635076) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 198+87-0 = 285 from rfl] at hbill
  exact hbill


theorem LeftFee147Run0 : bill 198 87 cutLeft0 249 147 = 116912667 := by
  rw [cutLeft0,billBase,LeftFee147Box0]

theorem LeftFee147Run1 : bill 198 87 cutLeft1 249 147 = 120914108 := by
  exact billSolve cutLeft0 cutLeft1 21 38 42 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run0 LeftFee147Box1 LeftFee147Box2 (by decide +kernel)

theorem LeftFee147Run2 : bill 198 87 cutLeft2 249 147 = 122552702 := by
  exact billSolve cutLeft1 cutLeft2 21 37 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run1 LeftFee147Box3 LeftFee147Box4 (by decide +kernel)

theorem LeftFee147Run3 : bill 198 87 cutLeft3 249 147 = 124053873 := by
  exact billSolve cutLeft2 cutLeft3 22 36 44 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    LeftFee147Run2 LeftFee147Box5 LeftFee147Box6 (by decide +kernel)

theorem LeftFee147Run4 : bill 198 87 cutLeft4 249 147 = 125276186 := by
  exact adjustSolve cutLeft3 cutLeft4 22 35 45 22 44
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=198) (w:=87) (y:=36) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    LeftFee147Run3 LeftFee147Box7 LeftFee147Box8 (by decide +kernel)

theorem LeftFee147 : bill 198 87 cutLeft 249 147 = 128764604 := by
  exact adjustSolve cutLeft4 cutLeft 24 34 49 22 45
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=198) (w:=87) (y:=36) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    LeftFee147Run4 LeftFee147Box9 LeftFee147Box10 (by decide +kernel)

end Az.Bevel.Tilt.Stair
end
end

/- TowerQuadRight -/
section
set_option linter.all false
set_option Elab.async false
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Az.Bevel.Tilt.Stair
open Az.Contact Finset Module
open scoped Classical
variable {k ι : Type} [Field k]

theorem RightVolumeBox0 : Tilt.volume 197 84 19 38 38 247 132078 (147*178324-132078) = 27394719979614 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox1 : Tilt.volume 197 84 20 37 40 247 132078 (147*178324-132078) = 28445768855610 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox2 : Tilt.volume 197 84 19 37 38 247 132078 (147*178324-132078) = 27380257303758 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox3 : Tilt.volume 197 84 20 36 41 247 132078 (147*178324-132078) = 28819294999524 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox4 : Tilt.volume 197 84 20 36 40 247 132078 (147*178324-132078) = 28384163949324 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox5 : Tilt.volume 197 84 21 35 42 247 132078 (147*178324-132078) = 29114663918874 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox6 : Tilt.volume 197 84 20 35 41 247 132078 (147*178324-132078) = 28716592982064 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox7 : Tilt.volume 197 84 21 34 43 247 132078 (147*178324-132078) = 29287310574684 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox8 : Tilt.volume 197 84 21 34 42 247 132078 (147*178324-132078) = 28963883539662 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox9 : Tilt.volume 197 84 23 33 47 247 132078 (147*178324-132078) = 29999841247662 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeBox10 : Tilt.volume 197 84 21 33 43 247 132078 (147*178324-132078) = 29081380653444 :=
  facetVolume (by decide) (by decide) (by decide) (by decide +kernel)

theorem RightVolumeRun0 : volume 197 84 cutRight0 247 132078 (147*178324-132078) = 27394719979614 := by
  rw [cutRight0,volumeBase,RightVolumeBox0]

theorem RightVolumeRun1 : volume 197 84 cutRight1 247 132078 (147*178324-132078) = 28460231531466 := by
  exact volumeSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun0 RightVolumeBox1 RightVolumeBox2 (by decide +kernel)

theorem RightVolumeRun2 : volume 197 84 cutRight2 247 132078 (147*178324-132078) = 28895362581666 := by
  exact volumeSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun1 RightVolumeBox3 RightVolumeBox4 (by decide +kernel)

theorem RightVolumeRun3 : volume 197 84 cutRight3 247 132078 (147*178324-132078) = 29293433518476 := by
  exact volumeSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun2 RightVolumeBox5 RightVolumeBox6 (by decide +kernel)

theorem RightVolumeRun4 : volume 197 84 cutRight4 247 132078 (147*178324-132078) = 29616860553498 := by
  exact volumeSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun3 RightVolumeBox7 RightVolumeBox8 (by decide +kernel)

theorem RightVolume : volume 197 84 cutRight 247 132078 (147*178324-132078) = 30535321147716 := by
  exact volumeSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightVolumeRun4 RightVolumeBox9 RightVolumeBox10 (by decide +kernel)

theorem RightFee147Box0 : Tilt.bill 197 84 19 38 38 247 147 = 106126233 := by
  have hg : Guards 197 84 19 38 38 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 38 38 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=106126233) (C:=11026050) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box1 : Tilt.bill 197 84 20 37 40 247 147 = 110125415 := by
  have hg : Guards 197 84 20 37 40 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 37 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=110125415) (C:=7917224) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box2 : Tilt.bill 197 84 19 37 38 247 147 = 106070493 := by
  have hg : Guards 197 84 19 37 38 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 19 37 38 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=106070493) (C:=10795230) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box3 : Tilt.bill 197 84 20 36 41 247 147 = 111549059 := by
  have hg : Guards 197 84 20 36 41 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 41 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=111549059) (C:=6074172) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box4 : Tilt.bill 197 84 20 36 40 247 147 = 109888791 := by
  have hg : Guards 197 84 20 36 40 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 36 40 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=109888791) (C:=7734440) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box5 : Tilt.bill 197 84 21 35 42 247 147 = 112677464 := by
  have hg : Guards 197 84 21 35 42 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 35 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=112677464) (C:=5295515) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box6 : Tilt.bill 197 84 20 35 41 247 147 = 111156429 := by
  have hg : Guards 197 84 20 35 41 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 20 35 41 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=111156429) (C:=5889316) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box7 : Tilt.bill 197 84 21 34 43 247 147 = 113341750 := by
  have hg : Guards 197 84 21 34 43 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=113341750) (C:=3870189) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box8 : Tilt.bill 197 84 21 34 42 247 147 = 112103408 := by
  have hg : Guards 197 84 21 34 42 34 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 34 42 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetFee (c:=112103408) (C:=5108531) hg hr (by decide) (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-34 = 247 from rfl] at hbill
  exact hbill

theorem RightFee147Box9 : Tilt.bill 197 84 23 33 47 281 147 = 116291315 + Hinge.correction 197 84 33 147 := by
  have hg : Guards 197 84 23 33 47 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 23 33 47 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=116291315) (C:=1371510) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee147Box10 : Tilt.bill 197 84 21 33 43 281 147 = 112757722 + Hinge.correction 197 84 33 147 := by
  have hg : Guards 197 84 21 33 43 0 147 :=
    ⟨⟨⟨by decide,by decide,by decide,by decide⟩,by decide,by decide,by decide⟩,
      by decide,by decide,by decide,by decide⟩
  have hr : Rim 197 84 21 33 43 147 :=
    ⟨by decide,by decide,by decide,by decide,by decide,by decide,by decide⟩
  have hbill := facetTail (c:=112757722) (C:=3681021) hg hr (by decide) (by decide) (by decide)
    (by decide +kernel) (by decide +kernel)
  rw [show 197+84-0 = 281 from rfl] at hbill
  exact hbill


theorem RightFee147Run0 : bill 197 84 cutRight0 247 147 = 106126233 := by
  rw [cutRight0,billBase,RightFee147Box0]

theorem RightFee147Run1 : bill 197 84 cutRight1 247 147 = 110181155 := by
  exact billSolve cutRight0 cutRight1 20 37 40 19 38
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run0 RightFee147Box1 RightFee147Box2 (by decide +kernel)

theorem RightFee147Run2 : bill 197 84 cutRight2 247 147 = 111841423 := by
  exact billSolve cutRight1 cutRight2 20 36 41 20 40
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run1 RightFee147Box3 RightFee147Box4 (by decide +kernel)

theorem RightFee147Run3 : bill 197 84 cutRight3 247 147 = 113362458 := by
  exact billSolve cutRight2 cutRight3 21 35 42 20 41
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run2 RightFee147Box5 RightFee147Box6 (by decide +kernel)

theorem RightFee147Run4 : bill 197 84 cutRight4 247 147 = 114600800 := by
  exact billSolve cutRight3 cutRight4 21 34 43 21 42
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl
    RightFee147Run3 RightFee147Box7 RightFee147Box8 (by decide +kernel)

theorem RightFee147 : bill 197 84 cutRight 247 147 = 118134393 := by
  exact adjustSolve cutRight4 cutRight 23 33 47 21 43
    (by decide) (by decide) (by decide) (by decide) rfl rfl rfl (n:=197) (w:=84) (y:=34) (m:=147)
    ⟨by decide,by decide,by decide,by decide,by decide⟩ ⟨by decide,by decide,by decide,by decide,by decide⟩ 
    RightFee147Run4 RightFee147Box9 RightFee147Box10 (by decide +kernel)

end Az.Bevel.Tilt.Stair
end
end
