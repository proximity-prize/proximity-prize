import ProximityPrize.SubmissionBinaryLower.TMoveAt69
set_option Elab.async false
set_option linter.all false
namespace ProximityPrize.SubmissionBinaryLower.G5LongBill
open T60 ugh
set_option maxHeartbeats 4000000
private theorem u4V_local {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) :
 let h:ℤ:=2 ^ l
 let d:=h*D
 let t:=k-r+w
 0 < h/\-h<=d/\8*h ∣ g/\h ∣ d/\h ∣ t/\
 (t<=-h\/h<=t\/t=0)/\
 (d < 0->(t<=-3*h\/3*h<=t\/t=h\/t=-h)/\2*h ∣ t-h):=by
 let h:ℤ:=2 ^ l
 have hp:0 < h:=by unfold h;positivity
 have hd:8*h ∣ (2:ℤ) ^ j:=by
  change (2:ℤ) ^ 3*2 ^ l ∣ _
  rw [mul_comm,<- pow_add];exact pow_dvd_pow _ lj
 have zz:h ∣ z:=(show h ∣ 8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by
  rw [mul_sub,<- hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo : -h<=h*D:=by
  have h₁ : D>=-1:=by have:=ft.lo;omega
  simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 ·rw [<- hc]
  rcases lt_trichotomy (u-v₀) 0 with h0 | h0 | h0
  ·left;simpa only [mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀<=-1 by omega) hp.le
  ·right;right;rw [h0,mul_zero]
  ·right;left;simpa only [mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-v₀ by omega) hp.le
 ·intro neg
  have nd:D < 0:=lt_of_not_ge (fun dn => not_lt.mpr (mul_nonneg hp.le dn) neg)
  have hmod:u % 2=1:=by have:=ft.lo;omega
  obtain ⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by
   apply mul_left_cancel₀ hp.ne'
   rw [<- hz,hb,mul_assoc,mul_left_comm]
  rw [<- hc]
  constructor
  ·rcases (show u-v₀<=-3\/3<=u-v₀\/u-v₀=1\/u-v₀=-1 by omega) with h0 | h0 | h0 | h0
   ·left;simpa only [mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;left;simpa only [mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;right;left;rw [h0,mul_one]
   ·right;right;right;rw [h0,mul_neg_one]
  ·have he:2 ∣ u-v₀ - 1:=by omega
   rw [mul_comm 2]
   simpa only [mul_sub,mul_one] using mul_dvd_mul_left h he
def qG5_6921:ueU:=⟨21084,32940,-54021,1,-32938,100000,-94314,32940,0⟩
theorem g5_q6921_good {j l:ℕ} (lj:l+3<=j) (hl:4<=l):qG5_6921.zDW 2174 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor bonus
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=u4V_local ft lj
 have pd:16 ∣ (2:ℤ) ^ l:=show (2:ℤ) ^ 4 ∣ 2 ^ l from pow_dvd_pow _ hl
 have gd:128 ∣ g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:16 ∣ k-r+w:=pd.trans tt
 have ds:16 ∣ (2:ℤ) ^ l*D:=pd.trans dd
 have lh:(16:ℤ)<=2 ^ l:=show (2:ℤ) ^ 4<=2 ^ l from pow_le_pow_right₀ (by decide) hl
 have hg8:0 < g->g=8*(2:ℤ) ^ l\/16*(2:ℤ) ^ l<=g:=by
  intro gp
  obtain ⟨m,hm⟩:=gg
  have hm1:1<=m:=by
   by_contra! h
   have h0:=mul_nonpos_of_nonneg_of_nonpos (show 0<=8*(2:ℤ)^l by positivity) (show m<=0 by omega)
   exact (not_le_of_gt gp) (hm.trans_le h0)
  rcases (show m=1\/2<=m by omega) with rfl | hm2
  ·left;simpa only [mul_one] using hm
  ·right;linarith only [hm,mul_le_mul_of_nonneg_left hm2 (show 0<=8*(2:ℤ)^l by positivity)]
 have hpar9:(2:ℤ) ^ l*D < 0->k-r+w<=9*(2:ℤ) ^ l\/11*(2:ℤ) ^ l<=k-r+w:=by
  intro neg
  obtain ⟨m,hm⟩:=(ng neg).2
  rcases (show m<=4\/5<=m by omega) with hm4 | hm5
  ·left;linarith only [hm,mul_le_mul_of_nonneg_left hm4 (show 0<=2*(2:ℤ)^l by positivity)]
  ·right;linarith only [hm,mul_le_mul_of_nonneg_left hm5 (show 0<=2*(2:ℤ)^l by positivity)]
 have mov (hn:(2:ℤ) ^ l*D < 0):=(ng hn).1
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg tt
 simp only [ueU.value,qG5_6921,zero_mul,add_zero]
 simp only [Bool.cond_true] at cs
 set P:ℤ:=(2:ℤ) ^ l
 set PD:ℤ:=P*D
 rcases cs with ⟨g0,wi,zero,z3,zl⟩ | ⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  have hi01:i=0\/i=1:=by omega
  have hv01:v=0\/v=1:=by omega
  have he01:e=0\/e=1:=by omega
  have hpd:PD < 0\/0<=PD:=by omega
  by_cases hw:w < 0
  ·have hwk:=zero hw
   rcases hpd with hneg | hpos
   ·have hmv:=mov hneg
    rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
     rcases zl with hzl | hzl <;> rcases stp with hst | hst | hst <;>
     rcases hmv with hm | hm | hm | hm <;> omega
   ·rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
     rcases zl with hzl | hzl <;> rcases stp with hst | hst | hst <;> omega
  ·have hr1:r<=1\/2<=r:=by omega
   have hw0:w=0\/1<=w:=by omega
   rcases hpd with hneg | hpos
   ·have hmv:=mov hneg
    rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
     rcases hw0 with rfl | hw1 <;> rcases hr1 with hr1 | hr2 <;>
     rcases zl with hzl | hzl <;> rcases stp with hst | hst | hst <;>
     rcases hmv with hm | hm | hm | hm <;> omega
   ·rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
     rcases hr1 with hr1 | hr2 <;> rcases zl with hzl | hzl <;>
     rcases stp with hst | hst | hst <;> omega
 ·have gp:0 < g:=by omega
  have hg8':=hg8 gp
  have hi01:i=0\/i=1:=by omega
  have hv01:v=0\/v=1:=by omega
  have he01:e=0\/e=1:=by omega
  rcases ht with ⟨hf0,hf1,hf2,hf3,hf4⟩ | ⟨hn0,hn1,hn2,hn3,hn4,hn5⟩ | ⟨hh0,hh1,hh2,hh3⟩
  · -- far
    have hpd:PD < 0\/0<=PD:=by omega
    rcases hpd with hneg | hpos
    ·have hmv:=mov hneg
     rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
      rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2 <;> rcases hmv with hm | hm | hm | hm <;> omega
    ·rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
      rcases hf1 with h1 | h1 <;> rcases hf2 with h2 | h2 <;> omega
  · -- near
    have hr3:r<=1\/r=2\/r=3\/4<=r:=by omega
    have hgd_div:16 ∣ g-PD:=dvd_sub (dvd_trans (by decide:(16:ℤ) ∣ 128) gd) ds
    have hgpd:g<=PD\/16<=g-PD:=by
     obtain ⟨q,hq⟩:=hgd_div
     rcases (show q<=0\/1<=q by omega) with hq0 | hq1 <;> [left;right] <;> omega
    rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
     rcases hgpd with hgp0 | hgp1 <;> rcases hr3 with hr1 | rfl | rfl | hr4 <;>
     rcases hg8' with h8 | h16 <;> omega
  · -- high
    have hpd:PD < 0\/0<=PD:=by omega
    have hP16:P=16\/32<=P:=by omega
    rcases hpd with hneg | hpos
    ·have hmv:=mov hneg
     have hp9:=hpar9 hneg
     rcases hP16 with h16p | h32p
     ·rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
       rcases hg8' with h8 | h16 <;> rcases hp9 with h9 | h11
      all_goals
       first
       | omega
       | (have hr86:86<=r:=(by omega);have ha4:a<=3\/4<=a:=(by omega);rcases ha4 with ha4 | ha4 <;> omega)
     ·rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
       rcases hg8' with h8 | h16 <;> rcases hp9 with h9 | h11 <;> omega
    ·rcases hi01 with rfl | rfl <;> rcases hv01 with rfl | rfl <;> rcases he01 with rfl | rfl <;>
      rcases hg8' with h8 | h16 <;> omega
open ucl BetaKernel.Table
def paid6921 (x:ℕ->ℚ) (db dp cash:ℚ):Prop:=
 75107*db+54024*dp<=21084*(x 10/2)+32940*uDegree x-54021*yDegree x
  +(qDegree x-x 14)-32938*qDegree x+100000*(x 4+x 5)-94314*x 6-32940*16
  +2174*(cash+2*dp)
end ProximityPrize.SubmissionBinaryLower.G5LongBill
