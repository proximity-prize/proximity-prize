import ProximityPrize.SubmissionLower.FractionRates7063
import ProximityPrize.SubmissionLower.BookRectMetricRouteIso7054

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 570000
set_option maxRecDepth 24000
set_option backward.isDefEq.respectTransparency false

namespace Koala7054
open Koala7000.IsolatedJet22J (p7000)
open scoped Classical
noncomputable section
namespace Rect
namespace Ladder
namespace Route

structure BaseOKFrac (s : Suite) (ss tt : ℕ) : Prop where
  ep : 0 < s.p.e
  small : s.p.D+s.p.a+s.p.b < p7000
  order : s.p.i ≤ s.p.j
  late : s.p.j ≤ s.start
  sn : s.start ≤ s.n
  nn2 : s.n ≤ s.n2
  fit : ss*s.marks ≤ tt*(s.n2-s.start)
  fitCol : ss*s.marksCol ≤ tt*(s.n-s.start)
  step : s.n ≤ s.p.m
  step2 : s.n2 ≤ s.p.m
  ms : s.p.m < 4000
  ml : s.marks < p7000
  mlCol : s.marksCol < p7000
  extra : ss*s.extra ≤ tt*(s.p.m-s.n2)
  xl : s.extra < p7000
  kp : 0 < s.p.k
  kh : s.p.k ≤ 140
  kd : s.p.D ≤ (s.p.g+1)*s.p.k
  gp : s.p.g < p7000
  gw : s.p.w / 2 ≤ s.p.g
  gi : 2*((s.p.m-s.p.i)+1) ≤ s.p.g+1
  lp : s.p.l < p7000
  zw : s.p.z ≤ s.p.w
  lz : s.p.z ≤ s.p.l+s.p.l
  lj : 2*((s.p.m-s.p.j)+1) ≤ s.p.l+1
  wp : 2 ≤ s.p.w
  we : s.p.w = 2*(s.p.w/2)
  wd : s.p.w ≤ s.p.D
  ap : 0 < s.p.a
  bp : 0 < s.p.b
  ttpos : 0 < tt
  ratio : tt ≤ ss
  ceil : ss ≤ tt*s.p.e

def BaseOKFrac.run (s : Suite) (ss tt : ℕ) : Bool :=
  ((decide (0 < tt) && decide (tt ≤ ss)) && decide (ss ≤ tt*s.p.e)) &&
  ((((decide (0 < s.p.e) &&
    (decide (s.p.D+s.p.a+s.p.b < p7000) &&
    decide (s.p.i ≤ s.p.j))) &&
    (decide (s.p.j ≤ s.start) &&
    (decide (s.start ≤ s.n) &&
    (decide (s.n ≤ s.n2) &&
    (decide (ss*s.marks ≤ tt*(s.n2-s.start)) &&
    (decide (ss*s.marksCol ≤ tt*(s.n-s.start)) &&
    (decide (s.n ≤ s.p.m) &&
    decide (s.n2 ≤ s.p.m)))))))) &&
    ((decide (s.p.m < 4000) &&
    (decide (s.marks < p7000) &&
    (decide (s.marksCol < p7000) &&
    decide (ss*s.extra ≤ tt*(s.p.m-s.n2))))) &&
    (decide (s.extra < p7000) &&
    (decide (0 < s.p.k) &&
    decide (s.p.k ≤ 140))))) &&
    (((decide (s.p.D ≤ (s.p.g+1)*s.p.k) &&
    (decide (s.p.g < p7000) &&
    decide (s.p.w / 2 ≤ s.p.g))) &&
    (decide (2*((s.p.m-s.p.i)+1) ≤ s.p.g+1) &&
    (decide (s.p.l < p7000) &&
    decide (s.p.z ≤ s.p.w)))) &&
    ((decide (s.p.z ≤ s.p.l+s.p.l) &&
    (decide (2*((s.p.m-s.p.j)+1) ≤ s.p.l+1) &&
    decide (2 ≤ s.p.w))) &&
    ((decide (s.p.w = 2*(s.p.w/2)) &&
    decide (s.p.w ≤ s.p.D)) &&
    (decide (0 < s.p.a) &&
    decide (0 < s.p.b))))))

lemma BaseOKFrac.ok (s : Suite) (ss tt : ℕ) (h : BaseOKFrac.run s ss tt = true) : BaseOKFrac s ss tt := by
  simp only [BaseOKFrac.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨ttpos,ratio⟩,ceil⟩,h⟩ := h
  obtain ⟨⟨⟨⟨ep,⟨small,order⟩⟩,⟨late,⟨sn,⟨nn2,⟨fit,⟨fitCol,⟨step,step2⟩⟩⟩⟩⟩⟩⟩,⟨⟨ms,⟨ml,⟨mlCol,extra⟩⟩⟩,⟨xl,⟨kp,kh⟩⟩⟩⟩,⟨⟨⟨kd,⟨gp,gw⟩⟩,⟨gi,⟨lp,zw⟩⟩⟩,⟨⟨lz,⟨lj,wp⟩⟩,⟨⟨we,wd⟩,⟨ap,bp⟩⟩⟩⟩⟩ := h
  exact ⟨ep,small,order,late,sn,nn2,fit,fitCol,step,step2,ms,ml,mlCol,extra,xl,kp,kh,kd,gp,gw,gi,lp,zw,lz,lj,wp,we,wd,ap,bp,ttpos,ratio,ceil⟩


variable {s : Suite} {ss tt : ℕ}

structure SoundFrac (s : Suite) (hi ss tt : ℕ) : Prop where
  base : BaseOKFrac s ss tt
  fees : RateListFrac s ss tt
  main : IsoOK s.p hi s.w₃ s.marks s.surface
  col : IsoOK s.p hi s.col s.marksCol s.pillar
  windGuard : s.dmax = 0 ∨ (s.dmax < p7000 ∧ 1000 * s.windLam hi < 129 * p7000)
  big : s.W ≤ s.D
  reach : s.p.D ≤ s.D
  width : s.p.w ≤ s.W
  even : s.W = 2*(s.W/2)
  d : s.num hi*s.surface.D ≤ s.den*s.D
  w : s.num hi*s.surface.W ≤ s.den*s.W
  a : s.num hi ≤ s.den*s.p.a
  fpos : 0 < s.df
  fhi : s.df < p7000
  tpos : 0 < s.dt
  thi : s.dt < p7000
  tlim : 542000*s.dt ≤ p7000
  ample : 6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)
  flex : 6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))

def SoundFrac.run (s : Suite) (hi ss tt : ℕ) : Bool :=
  ((((BaseOKFrac.run s ss tt &&
    RateListFrac.run s ss tt) &&
    (IsoOK.run s.p hi s.w₃ s.marks s.surface &&
    (IsoOK.run s.p hi s.col s.marksCol s.pillar &&
    decide (s.dmax = 0 ∨ (s.dmax < p7000 ∧ 1000 * s.windLam hi < 129 * p7000))))) &&
    ((decide (s.W ≤ s.D) &&
    decide (s.p.D ≤ s.D)) &&
    (decide (s.p.w ≤ s.W) &&
    (decide (s.W = 2*(s.W/2)) &&
    decide (s.num hi*s.surface.D ≤ s.den*s.D))))) &&
    (((decide (s.num hi*s.surface.W ≤ s.den*s.W) &&
    decide (s.num hi ≤ s.den*s.p.a)) &&
    (decide (0 < s.df) &&
    decide (s.df < p7000))) &&
    ((decide (0 < s.dt) &&
    decide (s.dt < p7000)) &&
    (decide (542000*s.dt ≤ p7000) &&
    (decide (6*(s.dt*s.p.quad 1+p7000*s.thin) < box3 s.dt*(p7000*s.thin)) &&
    decide (6*(s.df*s.p.tri index 0+s.col*(2*index)) < box3 s.df*(s.col*(2*index))))))))

lemma SoundFrac.ok (s : Suite) (hi ss tt : ℕ) (h : SoundFrac.run s hi ss tt = true) : SoundFrac s hi ss tt := by
  simp only [SoundFrac.run,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨base,fees⟩,⟨main,⟨col,wg⟩⟩⟩,⟨⟨big,reach⟩,⟨width,⟨even,d⟩⟩⟩⟩,⟨⟨⟨w,a⟩,⟨fpos,fhi⟩⟩,⟨⟨tpos,thi⟩,⟨tlim,⟨ample,flex⟩⟩⟩⟩⟩ := h
  exact ⟨BaseOKFrac.ok _ _ _ base,RateListFrac.ok _ _ _ fees,IsoOK.ok _ _ _ _ _ main,IsoOK.ok _ _ _ _ _ col,wg,big,reach,width,even,d,w,a,fpos,fhi,tpos,thi,tlim,ample,flex⟩

lemma BaseOKFrac.stock (h : BaseOKFrac s ss tt) : Stock s.p := ⟨h.wp,h.we,h.wd,h.ap,h.bp⟩
lemma BaseOKFrac.jn (h : BaseOKFrac s ss tt) : s.p.j ≤ s.n := h.late.trans h.sn
lemma BaseOKFrac.good (h : BaseOKFrac s ss tt) : Good s.p :=
  ⟨h.ep,h.small,h.order,h.jn.trans h.step,(h.jn.trans h.step).trans_lt h.ms,
   h.kp,h.kh,h.kd,h.gp,h.gw,h.gi,h.lp,h.zw,h.lz,h.lj⟩

end Route
end Ladder
end Rect
end
end Koala7054
