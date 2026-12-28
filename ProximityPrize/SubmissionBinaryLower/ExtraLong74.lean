import ProximityPrize.SubmissionBinaryLower.IntSum75
import ProximityPrize.SubmissionBinaryLower.TShiftPoint70
set_option Elab.async false
set_option linter.all false
set_option maxHeartbeats 14200000
set_option maxRecDepth 16000
namespace ProximityPrize.SubmissionBinaryLower.T60
open ugh
private theorem a7 {j l:ℕ} {i b v k r e w g a z u n D:ℤ}
 (ft:Frame j l i b v k r e w g a z u n D) (lj:l+3<=j) :
 let h:ℤ:=2^l
 let d:=h*D
 let t:=k-r+w
 0<h/\ -h<=d/\8*h∣g/\h∣d/\h∣t/\
 (t<= -h\/h<=t\/t=0)/\(d<0->(t<= -3*h\/3*h<=t\/t=h\/t= -h)/\2*h∣t-h):=by
 let h:ℤ:=2^l
 have hp:0<h:=by unfold h;positivity
 have hd:8*h∣(2:ℤ)^j:=by
   change (2:ℤ)^3*2^l ∣ _
   rw [mul_comm,←pow_add];exact pow_dvd_pow _ lj
 have zz:h∣z:=(show h∣8*h from dvd_mul_left _ _).trans (hd.trans ft.zd)
 obtain ⟨v₀,hz⟩:=zz
 have hc:h*(u-v₀)=k-r+w:=by rw[mul_sub,←hz];have ho:=ft.ord;change h*u=_ at ho;omega
 have lo : -h<=h*D:=by
  have h₁:D>= -1:=by have:=ft.lo;omega
  simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left h₁ hp.le
 refine ⟨hp,lo,hd.trans ft.gd,dvd_mul_right _ _,⟨u-v₀,hc.symm⟩,?_,?_⟩
 ·rw [←hc]
  rcases lt_trichotomy (u-v₀) 0 with h0|h0|h0
  ·left;simpa only[mul_neg_one] using mul_le_mul_of_nonneg_left (show u-v₀<= -1 by omega) hp.le
  ·right;right;rw[h0,mul_zero]
  ·right;left;simpa only[mul_one] using mul_le_mul_of_nonneg_left (show 1<=u-v₀ by omega) hp.le
 ·intro neg
  have nd:D<0:=lt_of_not_ge (fun dn=>not_lt.mpr (mul_nonneg hp.le dn) neg)
  have hmod:u%2=1:=by have:=ft.lo;omega
  obtain ⟨b₀,hb⟩:=hd.trans ft.zd
  have ev:v₀=8*b₀:=by apply mul_left_cancel₀ hp.ne';rw [←hz,hb,mul_assoc,mul_left_comm]
  rw [←hc]
  constructor
  ·rcases (show u-v₀<= -3\/3<=u-v₀ \/u-v₀=1\/u-v₀= -1 by omega) with h0|h0|h0|h0
   ·left;simpa only[mul_comm h (-3)] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;left;simpa only[mul_comm h 3] using mul_le_mul_of_nonneg_left h0 hp.le
   ·right;right;left;rw[h0,mul_one]
   ·right;right;right;rw[h0,mul_neg_one]
  ·have he:2∣u-v₀-1:=by omega
   rw[mul_comm 2]
   simpa only[mul_sub,mul_one] using mul_dvd_mul_left h he
def uAUr:ueU:=⟨3,10,0,2,-10,14,0,10,0⟩
theorem kzP {j l:ℕ} (lj:l+3<=j) (hl:l=6):uAUr.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAUr,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAA9:ueU:=⟨13,13,15,-2,-13,28,-50,13,0⟩
theorem kzN {j l:ℕ} (lj:l+3<=j) (hl:l=2\/l=3):uAA9.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4\/(2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAA9,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> first|omega|grind -ring (liaSteps:=2400)
 ·omega
def uABA:ueU:=⟨14,14,-15,-3,-13,17,-56,14,0⟩
theorem kzO {j l:ℕ} (lj:l+3<=j) (hl:l=2\/l=3):uABA.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4\/(2:ℤ)^l=8:=by rcases hl with rfl|rfl <;> decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uABA,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> first|omega|(have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> first|omega|grind -ring (liaSteps:=2400)
 ·have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  have ab:g=32\/g=64\/g>=96:=(by clear * - gd ge;omega)
  have pp:(2:ℤ)^l=8->8∣k-r+w:=by intro h8;rw[←h8];exact tt
  clear * - a8 a9 ab an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> rcases ab with gg|gg|gg
  ·by_cases h3:r<=20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:r<=21
   ·omega
   ·by_cases h4:k-r+w<=36
    ·omega
    ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=80
     ·omega
     ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases h3:k-r+w<=40
   ·by_cases h4:r<=23
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=25
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=43
    ·omega
    ·by_cases h5:k-r+w<=80
     ·by_cases h6:r<=45
      ·omega
      ·by_cases h7:k-r+w<=72
       ·omega
       ·omega
     ·omega
  ·omega
  ·by_cases h3:r<=20
   ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=42
    ·omega
    ·omega
  ·omega
  ·by_cases h3:k-r+w<=40
   ·by_cases h4:r<=21
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=23
      ·omega
      ·omega
     ·omega
   ·omega
  ·rcases lh with hl4|hl8
   ·omega
   ·specialize pp hl8
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=80
     ·by_cases h6:r<=43
      ·omega
      ·by_cases h7:k-r+w<=72
       ·omega
       ·omega
     ·omega
  ·omega
def uAUs:ueU:=⟨5,5,-6,-1,-5,14,-2,5,0⟩
theorem kzQ {j l:ℕ} (lj:l+3<=j) (hl:l=2):uAUs.Good72 1 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have parity (hn:(2:ℤ)^l*D<0):=(ng hn).2
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,uAUs,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> first|omega|grind -ring (liaSteps:=2400)
 ·have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  have ab:g=32\/g=64\/g>=96:=(by clear * - gd ge;omega)
  have pp:(2:ℤ)^l*D<0->8∣k-r+w-4:=by intro hn;specialize parity hn;rw[lh] at parity;exact parity
  clear * - a8 a9 ab an so wm wv wp va ve bn bi er td lo lh upp floor pos pp
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> rcases ab with gg|gg|gg
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=20
    ·omega
    ·by_cases h5:k-r+w<=36
     ·omega
     ·by_cases h6:r<=22
      ·by_cases h7:a<=1
       ·omega
       ·omega
      ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=21
    ·omega
    ·by_cases h5:k-r+w<=36
     ·by_cases h6:r<=23
      ·omega
      ·by_cases h7:k-r+w<=28
       ·omega
       ·omega
     ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=41
    ·omega
    ·by_cases h5:k-r+w<=84
     ·by_cases h6:r<=43
      ·omega
      ·omega
     ·omega
   ·omega
  ·omega
  ·omega
  ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:r<=20
    ·omega
    ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    by_cases h4:k-r+w<=36
    ·by_cases h5:r<=23
     ·omega
     ·omega
    ·omega
   ·omega
  ·by_cases hn:(2:ℤ)^l*D<0
   ·specialize pp hn
    omega
   ·omega
  ·omega
def uAUt:ueU:=⟨3,13,0,3,-13,58,0,13,0⟩
theorem kzR {j l:ℕ} (lj:l+3<=j) (hl:l=4):uAUt.Good72 2 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUt,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUu:ueU:=⟨3,13,0,3,-13,13,-14,13,5⟩
theorem kzS {j l:ℕ} (lj:l+3<=j) (hl:l=6):uAUu.Good72 4 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUu,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> first|omega|grind -ring (liaSteps:=2400)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUv:ueU:=⟨7,7,-7,-1,-7,8,-28,7,0⟩
theorem kzT {j l:ℕ} (lj:l+3<=j) (hl:4<=l):uAUv.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUv,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> first|omega|(have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
def uAUw:ueU:=⟨7,7,-6,-1,-7,8,-28,7,0⟩
theorem kzU {j l:ℕ} (lj:l+3<=j) (hl:4<=l):uAUw.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng tt dd gg pd
 simp only [ueU.value,uAUw,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have a8:i=0/\v=0\/i=0/\v=1\/i=1/\v=0:=by clear * - ii iv vn;omega
  have a9:e=0\/e=1:=by clear * - en eu;omega
  rcases a8 with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> rcases a9 with rfl|rfl <;> first|omega|(have hw:w<=0\/1<=w:=(by omega);rcases hw with hw|hw <;> by_cases ht:r<=3 <;> omega)
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·omega
namespace G75L0z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 64)) (.var 3))) (.le (.num 0) (.add (.num 64) (.neg (.var 3)))))) (.leaf (.le (.num 0) (.var 6)))) (.branch 3 (.leaf (.le (.num 0) (.var 9))) (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2)))))))) (.branch 7 (.branch 6 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 5))) (.var 8))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 5))) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 8 (.leaf (.le (.num 0) (.add (.var 6) (.var 7)))) (.branch 9 (.leaf (.le (.num 0) (.add (.var 1) (.var 3)))) (.leaf (.alt (.le (.num 0) (.var 1)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 3)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 3)) (.var 7)) (.neg (.var 8))) (.var 10))) (.alt (.both (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 3) (.neg (.var 7))) (.var 8)) (.neg (.var 10))))) (.both (.le (.num 0) (.add (.add (.add (.var 3) (.var 7)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.neg (.var 7))) (.var 8)) (.neg (.var 10)))))))))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 0)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 10)))))) (.branch 13 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 8)) (.neg (.var 10))))) (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 7) (.var 10)))))))) (.branch 17 (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 6)) (.neg (.var 9)))) (.le (.num 0) (.neg (.var 2))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-48986) (.var 0))) (.mulL (-434130) (.var 1))) (.mulL (434130) (.var 2))) (.mulL (434130) (.var 4))) (.mulL (-434130) (.var 6))) (.mulL (-94395) (.var 7))) (.mulL (-434130) (.var 8))) (.mulL (-434130) (.var 9))) (.mulL (-94395) (.var 10)))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))) (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 9 (.step 18 (.sum 13 4 0x404202e04880c) (.step 14 (.sum 31 10 0x41069fd202469fd20242e1760382fd680a2978b802170bb038d3fa4029a7f480234fe9019) (.sum 31 9 0x34fe90120bf5a028d3fa4008000041069fd202469fd2014d3fa4065a7f48020b85d81c))) (.step 9 (.step 14 (.sum 31 11 0xd3fa4049a7f480834fe90080bf5a0290211a07000004100b85d8068108d009a7f48002042340734fe9019) (.sum 33 11 0xd3fa40485132503805fad0161a7f480cb3089801869fd202069fd20008090780211f07003869fd201000000820)) (.step 9 (.sum 33 11 0xed716048000010410120f00423e0e00d0d3fa4040fa2cf0002899280c66113003017eb405869fd203234fe9008) (.step 9 (.step 15 (.sum 33 11 0xd3fa404069fd2010cc22601e02fd680b40483c0100cbb900034fe901923e0e00d0ed7160485132501800000820) (.sum 33 11 0x17eb40585132501834fe9010032ee4000ed716048000010410120f00423e0e00d0d3fa40659844c00c34fe901e)) (.step 14 (.step 17 (.step 19 (.sum 13 9 0x81c411204d008800407202d00d026) (.sum 31 11 0x2081a7f480ce9fd20260bf5a028d3fa4011a7f480534fe9001170bb01ca5e2e0085c2ec0e34fe9010)) (.step 19 (.step 15 (.sum 13 9 0x80040e202d03c808409a039009026) (.sum 12 2 0x82281e)) (.sum 31 11 0x2e1760714bc5c010b85d80e69fd2014d3fa4041a7f480ce9fd202600001040d3fa40042fd680a34fe9004))) (.step 17 (.sum 31 9 0x34fe900269fd2044d3fa4011a7f480805fad0148108d03800002081a7f480cb4fe9013) (.step 19 (.sum 13 6 0x100080b409c09901081c) (.sum 32 11 0x5fad01434fe90198108d02634fe90040b85d8120b85d8220000082034fe90024084680a34fe901040846801))))))))
  h (by decide +kernel)
end G75L0z00
namespace G75L0z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 64)) (.var 4))) (.le (.num 0) (.add (.num 64) (.neg (.var 4)))))) (.branch 2 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 12))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 6))) (.var 11))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 6))) (.neg (.var 11))))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 12))) (.neg (.var 13))))) (.leaf (.le (.num 0) (.var 0)))) (.branch 10 (.leaf (.le (.num 0) (.add (.var 2) (.var 4)))) (.leaf (.le (.num 0) (.var 1))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 1)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 13))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (-64) (.var 10))) (.neg (.var 11))) (.var 13))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.mulL (64) (.var 10))) (.var 11)) (.neg (.var 13))))))) (.branch 14 (.leaf (.both (.le (.num 0) (.add (.var 5) (.mulL (-512) (.var 9)))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL (512) (.var 9)))))) (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 4)) (.var 5)))))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 5))) (.var 11)) (.var 13))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 5))) (.neg (.var 11))) (.neg (.var 13)))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 11))) (.mulL (-4) (.var 12))) (.neg (.var 13)))))) (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-48986) (.var 1))) (.mulL (-434130) (.var 2))) (.mulL (94395) (.var 3))) (.mulL (434130) (.var 5))) (.mulL (-434130) (.var 7))) (.mulL (-94395) (.var 8))) (.mulL (-434130) (.var 11))) (.mulL (-434130) (.var 12))) (.mulL (-94395) (.var 13))))) (.leaf (.alt (.le (.num 0) (.add (.num 359) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 360)) (.var 11))))))) (.branch 21 (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 179) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 180)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 332) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 333)) (.var 8)))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 665) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 666)) (.var 13)))))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 331) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 332)) (.var 8)))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.num 178) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 179)) (.var 6))))))) (.branch 29 (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0)))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.num 512) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 513)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 19 (.step 20 (.step 21 (.sum 16 9 0x80e1028081e101c0824800008102004182a) (.step 22 (.sum 34 12 0x408869fd201205c2ec02869fd201002fd6805069fd201e1a7f480700b85d80eb97af80009814800411dae60b0476b982a) (.step 23 (.step 24 (.sum 14 5 0x80ee011030601882c) (.step 25 (.sum 35 13 0x26052030069fd20240d3fa40041a7f4802034fe902a000001044069fd204002fd680a00b85d832034fe9032069fd207b4fe9001700b85d82c) (.step 26 (.sum 18 7 0x819020340830020b0080a040d2002e) (.sum 31 13 0xef97032000010443be5c039a7f481a05fad0141024805469fd2040d3fa40634fe9012e1c8a00849b420a1a7f48009a7f481e)))) (.sum 18 10 0x1c010101c02040081e800b8100e2000030060a0a00818)))) (.step 27 (.sum 18 8 0x2064081004092003604070082820000081e) (.step 23 (.step 22 (.sum 34 13 0x4084682c017eb40500b85d81802e17602a2b537000b85d800d834fe900210211a0404c0a401c0d3fa40484084681e0d3fa401000000822) (.step 28 (.step 29 (.sum 18 7 0x2002e02064081f020e00828040b0103a) (.sum 18 9 0x81008098100a020a0100d800b8081902078103a)) (.sum 35 13 0x69fd2002e04c0a405002e1760280d3fa40c80b85d82c069fd2008017eb40500d3fa40f034fe9012000001044069fd20e01a7f4801034fe9001))) (.step 30 (.sum 43 13 0x1f28981400f0ca8f00c00af203006001831a70100034fe9001b15e4060005c0010211a058005c2ec0050034fe9001200000010045a7f480000f001a7f48000816ef10f804) (.sum 22 8 0x4068008108000f0028040020780080600208001824))))) (.sum 13 4 0x4064099048808)) (.step 19 (.sum 13 4 0x813209101a80a) (.step 23 (.sum 33 14 0x69fd20258916002e0a2d7806069fd204069fd200205fad014145af0130189160640000104408d518082c297802069fd207811aa301c1a7f4802) (.step 30 (.sum 39 13 0xb85d80c0000001044005c2ec09801a7f480d82e176002ed3fa40007800d3fa401001a7f48090034fe900200170bb03000d3fa400401a7f48120005fad014) (.sum 37 13 0x2f9d1002005c2ec07002fd68050074c0202003a60101e07ba7500201a7f4804802f9d104158600003c00561800d005c2ec028000002044069fd2001)))))
  h (by decide +kernel)
end G75L0z03
namespace G75L1z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 6)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))) (.branch 4 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 2))) (.var 5))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 2))) (.neg (.var 5)))))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 3)) (.mulL (2) (.var 4))) (.mulL (-4) (.var 6))) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.var 1) (.neg (.var 6)))))) (.branch 8 (.leaf (.both (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.var 7))) (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.neg (.var 7)))))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.mulL (-4) (.var 0)) (.var 3)) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5))))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (20) (.var 0))) (.mulL (-2) (.var 1))) (.mulL (-12) (.var 3))) (.mulL (-5) (.var 4))) (.mulL (-5) (.var 5))) (.mulL (20) (.var 6))) (.var 7)))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))))) (.branch 13 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0)))))))) (.branch 17 (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 2)))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 7))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 9 (.sum 15 8 0x50214048400080e10284030404100a) (.step 11 (.sum 15 8 0xa02c204840a100a101ca0430060800) (.step 12 (.sum 15 8 0x1000405840760181028a0408050812) (.step 13 (.sum 13 4 0x403a04a034804) (.step 14 (.sum 16 9 0x814601aa01c6002100a080e401690003006) (.step 15 (.sum 14 8 0x2038806e06181e205901a2029802) (.step 16 (.sum 14 7 0x1020201c81880708022010810) (.step 17 (.sum 17 9 0x20060407a808940050000040a0c058603c4020) (.step 18 (.sum 14 7 0x8108088802201c8044090818) (.step 19 (.sum 16 9 0x38162806281030265024280ed8000814a002) (.sum 16 7 0x10142016280aa002182698005010)))))))))))
  h (by decide +kernel)
end G75L1z02
namespace G75L1z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 4)) (.var 3))) (.le (.num 0) (.add (.num 4) (.neg (.var 3)))))) (.branch 2 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 11))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 2)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 5))) (.var 10))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 5))) (.neg (.var 10))))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.var 0)))) (.branch 10 (.leaf (.le (.num 0) (.add (.var 1) (.var 3)))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (-4) (.var 9))) (.neg (.var 10))) (.var 12))) (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.mulL (4) (.var 9))) (.var 10)) (.neg (.var 12)))))))) (.branch 13 (.branch 12 (.leaf (.both (.le (.num 0) (.add (.var 4) (.mulL (-32) (.var 8)))) (.le (.num 0) (.add (.neg (.var 4)) (.mulL (32) (.var 8)))))) (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 3)) (.var 4))))) (.branch 14 (.leaf (.le (.num 0) (.add (.var 2) (.neg (.var 11))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 4))) (.var 10)) (.var 12))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 4))) (.neg (.var 10))) (.neg (.var 12)))))))))) (.branch 23 (.branch 19 (.branch 17 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 10))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 2))) (.mulL (4) (.var 4))) (.mulL (5) (.var 6))) (.mulL (4) (.var 10))) (.mulL (-5) (.var 12)))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 0))) (.le (.num 0) (.add (.num 1) (.neg (.var 0))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-5) (.var 1))) (.mulL (-2) (.var 2))) (.mulL (5) (.var 4))) (.mulL (-12) (.var 6))) (.mulL (-5) (.var 7))) (.mulL (-5) (.var 10))) (.mulL (20) (.var 11))) (.var 12)))))) (.branch 21 (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 9)))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 20) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 21)) (.var 7)))))))) (.branch 27 (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8)))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 9))))))) (.branch 29 (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 5)))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 25) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 26)) (.var 10))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 19 (.step 20 (.sum 17 12 0xc0e0405700003804180c100a0501a280a281306040300c080e) (.sum 17 13 0x501214084c09a805050144c0684091103c380228008a071c008780a)) (.step 17 (.step 21 (.step 22 (.step 23 (.sum 16 9 0x102c182e081c082a0810080e101820048000) (.step 24 (.step 25 (.sum 18 11 0xa0220e0c8482e14070280e0802050101404850188c0001024) (.step 26 (.sum 15 7 0x4055c02102a306460184074034) (.step 27 (.sum 21 14 0x603b10030004120400981404402814014090280d00500208817040060240200c05c03036) (.step 20 (.sum 17 12 0x64097e000c05c3815400748089206c5008480e380a050485818) (.sum 14 9 0x380480a080860b10266018814203080e))))) (.sum 18 9 0x102c020381016800c0082a0e0101806020700810))) (.step 26 (.sum 16 8 0x815081c082c2034102a081080001018) (.step 20 (.step 25 (.sum 18 12 0x200c81008280882814180080824140402812140739800280d07818) (.step 28 (.step 27 (.step 24 (.sum 18 8 0x80a00836020b008150405c1032800c0081d) (.sum 18 10 0x80a01016020b0203804034100a02054081c020420030)) (.sum 17 13 0x403808123000850392028a011260b0902a200d2800840c8a0242836)) (.sum 13 4 0x404203207082a))) (.step 29 (.step 24 (.sum 21 14 0x140500303a0440b818008050280301d0140900a0041001910030004120240201404410026) (.sum 18 8 0x20702804800c0081e060a81016020180810)) (.step 23 (.step 28 (.sum 18 13 0x1883af0088f0126207088200c091c80d1a0b8f0011602bc028e40e0f014) (.sum 13 4 0x4042031055038)) (.sum 15 12 0x705d8088812280e5011404880f080c5074a0728009026)))))) (.step 22 (.sum 15 11 0x1400540e6022300540494152810701c80210161024) (.step 27 (.step 26 (.sum 17 12 0x8011160b1200428152800840382048281c28090a0404010a034) (.step 24 (.sum 21 13 0x1100300140a0040201005400824050110280d00606c0301d0140082205c0502406002) (.sum 18 12 0x800c060080c090a0023c00410164008880103c048801c1e038381e))) (.step 20 (.sum 17 12 0x2c1508055e025a0223c1b1e071101c302430042a009e0028028) (.step 29 (.step 24 (.sum 21 13 0x303a004120280a01102e0600201400828088050240301d008040200a80502910030) (.sum 18 12 0x200d8f0121e038801c2800810164008860083c0043024800c0381e)) (.step 24 (.sum 19 12 0x70540a0380c1d0a0220900404090100bc00300a002080200c0e05012) (.sum 18 12 0x200e830242800a00303c048f00118020101620070381e1e0390022))))))) (.step 30 (.step 24 (.step 26 (.sum 21 12 0x30030600f0230240e8150800706c08a250003a03401c120920600e0101b01c) (.step 20 (.step 22 (.sum 19 12 0x70483c07060160281523024280a07811070082001d4a000640c06006) (.step 28 (.step 23 (.sum 18 13 0xa028c600048220e0282815060b8481c02090280e1203428121a0609038) (.sum 17 13 0x100d0c0e400b81048201550030a0481030203824160608830008028)) (.sum 21 14 0x220060030230140082003005028008240501a00a0480e0040901a0801c0040180603a08817))) (.sum 21 14 0x200c088170140081c00a2006002812004120240682004c0800c0180e8280a00604602814))) (.sum 18 8 0x20782804800c01016060f0082202018081c)) (.step 24 (.sum 19 12 0xa024200180c1105001190040805c1c1e01024040340a03a00180181c) (.sum 18 12 0xc090801c800c0381e28018f00150008802218068780e3c0481016)))))
  h (by decide +kernel)
end G75L1z03
namespace G75L1z10
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 4)) (.var 2))) (.le (.num 0) (.add (.num 4) (.neg (.var 2)))))) (.branch 2 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.var 9))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1)))))) (.branch 6 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 4))) (.var 8))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 4))) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.var 8)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.var 5) (.var 6)))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 5)) (.mulL (2) (.var 6))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 2)))))) (.branch 12 (.branch 11 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 2)) (.neg (.var 6))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 2)) (.var 6)) (.neg (.var 8))) (.var 10))) (.alt (.both (.le (.num 0) (.add (.add (.add (.neg (.var 2)) (.var 6)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 2) (.neg (.var 6))) (.var 8)) (.neg (.var 10))))) (.both (.le (.num 0) (.add (.add (.add (.var 2) (.var 6)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 2)) (.neg (.var 6))) (.var 8)) (.neg (.var 10)))))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (-4) (.var 7))) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.mulL (4) (.var 7))) (.var 8)) (.neg (.var 10))))))) (.branch 13 (.leaf (.both (.le (.num 0) (.var 3)) (.le (.num 0) (.neg (.var 3))))) (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 8)) (.neg (.var 10))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 6) (.var 10))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.neg (.var 10))))))) (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.add (.neg (.num 1)) (.var 6)) (.var 10)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.neg (.var 9)))) (.le (.num 0) (.neg (.var 1)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 10))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.add (.num 1) (.neg (.var 6))))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-0xc645b64149d) (.var 0))) (.mulL (0xd29c4610f58) (.var 1))) (.mulL (0xbd365b61be9) (.var 3))) (.mulL (-35137115693750) (.var 5))) (.mulL (-0xc645b64149d) (.var 6))) (.mulL (-0xc645b64149d) (.var 8))) (.mulL (54500678193780) (.var 9))) (.mulL (2725033909689) (.var 10)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 4))))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 4)))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 7)))) (.le (.num 0) (.var 7))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 2) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 21 (.step 10 (.step 15 (.sum 57 9 0x13d3c56cedc801e34a711843d60150000000000020a027a78ad9db90205e9b2db0df481931916d905274060eded411b2560391162b3af0600046322db20a4e814) (.step 17 (.sum 57 9 0x8284458acebc1800117a6cb6c37d2064c645b64149d03c694e23087ac02a9e9e2b676e401104f4f15b3b72040c645b64149d0283b7b5046c9580e) (.step 17 (.sum 58 9 0x18c8b6c8293a0060eded411b256088c645b64149d01e2f4d96d86fa4064d29c4610f5802a0000000000040a06322db20a4e810989cb3fab412008c645b64149d014) (.step 22 (.step 23 (.sum 56 9 0x4f4f15b3b720225e9b2db0df48196322db20a4e81e6322db20a4e814694e23087ac02a6322db20a4e810b271f0d45c082e0000000000082829c096fcd9082c) (.sum 58 9 0x694e23087ac02a17a6cb6c37d2064000000000008284f4f15b3b72001813d3c56cedc8100eded411b2560b86322db20a4e81e18c8b6c8293a052016900ed28d802)) (.sum 57 9 0x694e23087ac02a9e9e2b676e4003717b6c2997e00b0bd365b61be90326322db20a4e81e1dbda82364ac0718c8b6c8293a05027a78ad9db902000000000000828))))) (.step 10 (.step 14 (.sum 57 10 0x38bdb614cbf00046322db20a4e8120000000000041413d3c56cedc8070d29c4610f58054c645b64149d0006322db20a4e80717a6cb6c37d20671916d90527400c6322db20a4e814) (.sum 58 10 0x18c8b6c8293a0506322db20a4e81231916d9052740005e9b2db0df481913d3c56cedc80718c8b6c8293a0061a5388c21eb00a800000000000828854f319685a800876f6a08d92b00e)) (.step 10 (.sum 58 10 0x17a6cb6c37d20646322db20a4e81431916d905274000000000000008281dbda82364ac0698c8b6c8293a006854f319685a80084f4f15b3b7200c1a5388c21eb00a86322db20a4e812) (.step 10 (.step 15 (.sum 57 9 0x76f6a08d92b01a0000000000041417a6cb6c37d20651162b3af0600044f4f15b3b7200cc645b64149d00f1a5388c21eb00a8c645b64149d0286322db20a4e812) (.step 16 (.sum 57 9 0x82831916d9052740a1dbda82364ac068d29c4610f580545e9b2db0df48194458acebc1800118c8b6c8293a0489e9e2b676e403d8c8b6c8293a020) (.sum 58 9 0xc645b64149d01e17a6cb6c37d20646322db20a4e8141dbda82364ac080694e23087ac02aa30cd9b9ea54008000000000008286322db20a4e80186322db20a4e812))) (.step 14 (.step 22 (.sum 56 8 0x6322db20a4e8156322db20a4e8126322db20a4e8105e9b2db0df48190000000000082829c096fcd9082cb271f0d45c081c694e23087ac02a) (.sum 57 9 0x18c8b6c8293a00600000000000414717b6c2997e00b0c645b64149d02a6322db20a4e81227a78ad9db900e31916d905274038d29c4610f580545e9b2db0df4819)) (.step 22 (.step 17 (.sum 57 9 0x76f6a08d92b00e31916d9052740a98c8b6c8293a0491162b3af060004000000000008282f4d96d86fa40ce322db20a4e8088d29c4610f580544f4f15b3b7201c) (.step 17 (.sum 56 8 0x694e23087ac02ab271f0d45c08226322db20a4e8126322db20a4e815000000000008286322db20a4e81029c096fcd9082c5e9b2db0df4819) (.step 23 (.sum 56 9 0x6322db20a4e812b271f0d45c082e6322db20a4e81529c096fcd9082c694e23087ac02a000000000008285e9b2db0df4819b271f0d45c08226322db20a4e810) (.step 24 (.sum 13 6 0x102a822415202e060800) (.sum 58 11 0x2016900ed28d80231916d9052740c05e9b2db0df481918c8b6c8293a0043b7b5046c9582e4f4f15b3b7200180000000000082818c8b6c8293a0286322db20a4e81204f4f15b3b72040062b47e7d5d82a))))) (.sum 58 9 0x5e9b2db0df481918c8b6c8293a0484f4f15b3b7201c1a5388c21eb00a98c8b6c8293a00618c8b6c8293a05400000000000828854f319685a80b076f6a08d92b00e))))))) (.step 25 (.sum 13 4 0x405c0c9018808) (.step 26 (.step 27 (.step 28 (.step 14 (.step 18 (.sum 14 9 0x1038201081c20388242020817202e034) (.sum 12 2 0x82482a)) (.sum 14 6 0x2021038202c81780d081c)) (.step 10 (.sum 12 2 0x836814) (.step 10 (.step 14 (.sum 57 10 0x1050c645b64149d00031916d90527409717b6c2997e000b1916d90527400c4f4f15b3b7201c31916d9052740a1a5388c21eb00218c8b6c8293a01c5e9b2db0df4819) (.sum 57 10 0xd29c4610f58010c645b64149d000bb4f4d795430010000000000020a0c645b64149d02827a78ad9db90103b7b5046c9580e18c8b6c8293a048bd365b61be9032eded411b256006)) (.step 10 (.sum 57 11 0x3b7b5046c958018eded411b25601427a78ad9db900106d43ec28bf8150000000000020a1dbda82364ac07027a78ad9db901031916d905274095da7a6bcaa1800827a78ad9db90285e9b2db0df4819) (.step 10 (.sum 14 4 0x80d08142000817) (.step 16 (.sum 56 11 0x88b159d78300025e9b2db0df481976f6a08d92b00a0da87d8517f02aeded411b256038eded411b25602013d3c56cedc8146322db20a4e81227a78ad9db901076f6a08d92b00100000000000828) (.step 18 (.sum 58 11 0x828173de4ce33c40aa8c3366e7a950026322db20a4e80e06322db20a4e8126322db20a4e8090c645b64149d00117a6cb6c37d20646322db20a4e81431916d90527402876f6a08d92b020) (.sum 12 2 0x82482a)))))))) (.step 14 (.sum 57 10 0x53812df9b210080000000000082834a711843d600418c8b6c8293a0d8bd365b61be90326322db20a4e8175938f86a2e040e18c8b6c8293a04053812df9b2100d8c8b6c8293a034) (.step 28 (.sum 14 6 0x80d1038202c8172070808) (.step 18 (.sum 57 10 0xbd365b61be903213d3c56cedc810000000000004144f4f15b3b720090c645b64149d06cc645b64149d03831916d90527405717b6c2997e00080c568fcfabb0103b7b5046c9580e) (.sum 12 2 0x82482a))))) (.step 10 (.step 15 (.sum 56 11 0xda87d8517f02aeded411b25601e5e9b2db0df48196322db20a4e81488b159d78300024f4f15b3b72034eded411b2560320000000000082813d3c56cedc81676f6a08d92b00a27a78ad9db9010) (.step 16 (.sum 56 10 0x88b159d78300020000000000082827a78ad9db9010694e23087ac0086322db20a4e81413d3c56cedc8165e9b2db0df4819eded411b25602076f6a08d92b01e4f4f15b3b72034) (.step 18 (.sum 58 10 0x6322db20a4e80d18c8b6c8293a02418c8b6c8293a05a8c3366e7a950021dbda82364ac080694e23087ac00831916d9052740785e9b2db0df481918c8b6c8293a05000000000000828) (.sum 12 2 0x82a824)))) (.step 10 (.sum 14 4 0x60020342050816) (.step 10 (.sum 58 11 0x6322db20a4e81218c8b6c8293a0518c8b6c8293a00627a78ad9db900c85e9b2db0df48191dbda82364ac0684f4f15b3b7200a0000000000020a0c645b64149d000854f319685a800819ff0d54c3a008) (.step 10 (.step 19 (.sum 13 4 0x415209a06480a) (.step 19 (.step 16 (.sum 57 9 0x5e9b2db0df481931916d9052740913d3c56cedc8098c645b64149d028000000000008284458acebc180011dbda82364ac068d29c4610f580118c8b6c8293a020) (.step 18 (.sum 58 9 0x28c3366e7a950021dbda82364ac0806322db20a4e81218c8b6c8293a0518c8b6c8293a02417a6cb6c37d2064000000000008281a5388c21eb0020c645b64149d026) (.sum 12 2 0x82482a))) (.step 19 (.step 15 (.sum 57 10 0xbd365b61be90338c8b6c8293a032c645b64149d00f31916d905274028eded411b25604c0000000000082831916d9052740a3fe9fe99456c008c645b64149d0245cf79338cf102a) (.step 18 (.sum 58 9 0x76f6a08d92b02618c8b6c8293a0480000000000082831916d9052740785e9b2db0df481918c8b6c8293a050694e23087ac008a30cd9b9ea540098c8b6c8293a024) (.sum 12 2 0x82a824))) (.step 19 (.step 16 (.sum 57 9 0x6322db20a4e81227a78ad9db901318c8b6c8293a05072c4884797c004694e23087ac0082f4d96d86fa40ce322db20a4e80818c8b6c8293a03400000000000828) (.sum 12 2 0x826820)) (.sum 12 6 0x80080481a814826806))))) (.sum 14 4 0x205880080d0815))))))))
  h (by decide +kernel)
end G75L1z10
namespace G75L1z12
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 4)) (.var 2))) (.le (.num 0) (.add (.num 4) (.neg (.var 2)))))) (.branch 2 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 10))))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))) (.branch 5 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 4))) (.var 9))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 4))) (.neg (.var 9)))))) (.leaf (.le (.num 0) (.var 9)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 5)) (.mulL (2) (.var 6))) (.mulL (-4) (.var 10))) (.neg (.var 11))))) (.branch 8 (.leaf (.both (.le (.num 0) (.add (.var 3) (.mulL (-32) (.var 8)))) (.le (.num 0) (.add (.neg (.var 3)) (.mulL (32) (.var 8)))))) (.leaf (.both (.le (.num 0) (.add (.var 0) (.mulL (-4) (.var 7)))) (.le (.num 0) (.add (.neg (.var 0)) (.mulL (4) (.var 7)))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 2)) (.var 3)))) (.leaf (.le (.num 0) (.add (.var 1) (.neg (.var 10)))))) (.branch 12 (.leaf (.both (.le (.num 0) (.add (.add (.var 6) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 9)) (.neg (.var 11)))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 0) (.neg (.var 3))) (.var 5)) (.var 9)))))))) (.branch 19 (.branch 16 (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-0xc645b64149d) (.var 0))) (.mulL (0xd29c4610f58) (.var 1))) (.mulL (0xbd365b61be9) (.var 3))) (.mulL (-35137115693750) (.var 5))) (.mulL (-0xc645b64149d) (.var 6))) (.mulL (-0xc645b64149d) (.var 9))) (.mulL (54500678193780) (.var 10))) (.mulL (2725033909689) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10)))))))) (.branch 22 (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 7))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))))) (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 6)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 13 (.sum 56 10 0x258e7eb6de180213d3c56cedc816243d6b7e2d00000487ad6fc5a01227a78ad9db900c13d3c56cedc80a0000000000081c6322db20a4e818694e23087ac006eded411b25601a) (.step 15 (.sum 13 4 0x403206901301e) (.step 16 (.sum 57 10 0x4b1cfd6dbc300413d3c56cedc81609e9e2b676e40d000000000002072ae76c847404040eded411b256014121eb5bf1680000121eb5bf1680484f4f15b3b720186322db20a4e818) (.step 17 (.sum 55 11 0x1d841db1ee16088243d6b7e2d0096322db20a4e818a103f021b48008ecba5ebe024020000000000040e2e1f8b58fa3006765d2f5f01202c90f5adf8b40003b2e97af80900f4f025d1c6e580c) (.step 18 (.sum 57 9 0x13d3c56cedc80c0243d6b7e2d0094f4f15b3b72009076f6a08d92b044243d6b7e2d00003084e77ed3b80118c8b6c8293a06000000000001038694e23087ac006) (.step 19 (.step 20 (.sum 58 11 0x18c8b6c8293a02619eaa2241aa20480000000000081c1a5388c21eb0018c645b64149d01818c8b6c8293a0473d544483544000717b6c2997e000876f6a08d92b02818c8b6c8293a0598c8b6c8293a004) (.step 21 (.sum 14 8 0x203202a4025828e0910174019804) (.step 22 (.step 23 (.step 24 (.sum 15 10 0x818080910302048403400010482010408a02c) (.sum 14 8 0xe09081660b880c20210302081804)) (.sum 57 9 0x487ad6fc5a01231916d9052740c0eded411b2560bb3c8c4b9907e0053d3c56cedc800409e9e2b676e406000000000002070487ad6fc5a0000694e23087ac006)) (.step 25 (.sum 60 12 0x18c8b6c8293a02c0eded411b25602a027a78ad9db900c05e9b2db0df480f076f6a08d92b0081769e9af2a86002013d3c56cedc8160eded411b25600406322db20a4e810bd365b61be9003200000000000081c00da87d8517f020) (.sum 58 11 0x13d3c56cedc8161dbda82364ac0630b6e5b966d00323fe9fe99456c0080000000000081c1a5388c21eb00184f4f15b3b720263b7b5046c958010185b72dcb3680e09e9e2b676e403013d3c56cedc811))))) (.step 25 (.sum 60 12 0xeded411b256004076f6a08d92b00800da87d8517f020bd365b61be9003206322db20a4e810013d3c56cedc81600000000000081c05e9b2db0df480f1769e9af2a8600218c8b6c8293a026027a78ad9db900c0eded411b25601e) (.sum 57 11 0x44deeff480de0084f4f15b3b7203ceded411b256004487ad6fc5a00190121eb5bf168038aaf4bb3719f00c27a78ad9db900c09e9e2b676e40b18c8b6c8293a06027a78ad9db90100000000000081c))))))))
  h (by decide +kernel)
end G75L1z12
namespace G75L1z13
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 4)) (.var 3))) (.le (.num 0) (.add (.num 4) (.neg (.var 3)))))) (.branch 2 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 11))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.var 2)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 5))) (.var 10))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 5))) (.neg (.var 10))))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.var 0)))) (.branch 10 (.leaf (.le (.num 0) (.add (.var 1) (.var 3)))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (-4) (.var 9))) (.neg (.var 10))) (.var 12))) (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.mulL (4) (.var 9))) (.var 10)) (.neg (.var 12)))))))) (.branch 13 (.branch 12 (.leaf (.both (.le (.num 0) (.add (.var 4) (.mulL (-32) (.var 8)))) (.le (.num 0) (.add (.neg (.var 4)) (.mulL (32) (.var 8)))))) (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 3)) (.var 4))))) (.branch 14 (.leaf (.le (.num 0) (.add (.var 2) (.neg (.var 11))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 4))) (.var 10)) (.var 12))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 4))) (.neg (.var 10))) (.neg (.var 12)))))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 10))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.both (.le (.num 0) (.add (.neg (.num 1)) (.var 0))) (.le (.num 0) (.add (.num 1) (.neg (.var 0))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-0xc645b64149d) (.var 1))) (.mulL (0xd29c4610f58) (.var 2))) (.mulL (0xbd365b61be9) (.var 4))) (.mulL (-35137115693750) (.var 6))) (.mulL (-0xc645b64149d) (.var 7))) (.mulL (-0xc645b64149d) (.var 10))) (.mulL (54500678193780) (.var 11))) (.mulL (2725033909689) (.var 12))))))) (.branch 20 (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 9)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 7)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 10))))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.num 20) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 21)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 12) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 13)) (.var 5)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 5))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 19 (.step 20 (.sum 16 10 0x3028081e180d800018241018081c200408260810) (.step 21 (.sum 57 13 0x176a939c0ea015503ff4f45be814176a939c0ea00a98c8b6c8293a003e01296670ff8246322db20a4e8092cb1e17f89ae008000000000020445e9b2db0df481c281ffa7a2df4061bb6093bab0e03abb6c8a94ecc0345e9b2db0df4810) (.step 22 (.step 23 (.step 24 (.sum 18 10 0x4020082e080a80814800c0100c02074082c0405c2028) (.sum 18 10 0x4038400402040202a02070282e020503026800c01016)) (.step 24 (.sum 61 13 0x822031916d9052740903fe9fe99456c0080c645b64149d00206322db20a4e82e8642b88abad8018004f4f15b3b7207431916d905274034076f6a08d92b00c043215c455d6c0b85fb8bbbf5eec0901dbda82364ac050013d3c56cedc82c) (.sum 58 12 0x31916d905274048164733d2d47016b2399e96a3800c069bec79a49801031916d9052740042e43775380281e34a711843d6009069bec79a49801c000000000004088d37d8f349300065ec85ed253e00086322db20a4e80e))) (.sum 59 12 0x5e9b2db0df48034b2c785fe26b8008b5904f632a7c0710b566de1f5402a2f4d96d86fa4058000000000010088785fef6e89dc0f63f4a85cad040246322db20a4e802410b566de1f54050bd365b61be900e31916d905274001)))) (.sum 57 11 0x18c8b6c8293a038d37d8f3493003869bec79a4980100b2399e96a380c34a711843d60092f642f6929f004c140c17aaa65001000000000008110b90ddd4e00a0798c8b6c8293a024d37d8f34930006)) (.step 25 (.step 26 (.step 19 (.sum 16 9 0x20040810081c8000101808321034080e1826) (.step 20 (.step 21 (.sum 17 12 0x180c060703021800014050a034101c101520150e010a0501806) (.sum 16 10 0x700410183006202a8000081408102834100e081c)) (.sum 57 12 0x231fdd6a15f01a19eaa2241aa2030bd365b61be9038000000000010222f4d96d86fa4082190ae22aeb60399eaa2241aa20506af1bd808af80a6322db20a4e8095b24f0810dae09a0017edb477c00cc645b64149d001))) (.step 22 (.step 20 (.sum 60 12 0xebd434f827e8100ebd434f827e81c272147d11c32004288014ea1ae600d1790d3c3f70881806322db20a4e812b654706dadf58000ffa7fa6515b01e00000000000082206322db20a4e8342f14f71aa29200a510029d435cc028) (.step 24 (.step 16 (.sum 61 13 0x13d3c56cedc82c031916d9052741a000000000000208831916d9052740410c85711575b003007fd3fd328ad801018c8b6c8293a0480eded411b25601806322db20a4e801006d43ec28bf81203b7b5046c9580a010c85711575b02e013d3c56cedc81d) (.sum 12 2 0x82082c)) (.sum 18 8 0x2070081e020401016800c02804060c80806))) (.step 21 (.step 19 (.sum 59 12 0x53812df9b2104c6322db20a4e80a831916d9052740a8b271f0d45c082c164e3e1a8b810381a5388c21eb002831916d9052740710648b3f7d8c8180c645b64149d025f3c8b1278856000000000000004110b271f0d45c0832) (.sum 59 12 0x18c8b6c8293a02417a6cb6c37d20700f4c17fd28281900000000000102229910dd98095068c645b64149d001843215c455d6c0aa190ae22aeb602aa30cd9b9ea5404c17a6cb6c37d20b0694e23087ac0050c645b64149d001)) (.step 23 (.step 20 (.sum 16 10 0x81e180a081c8000082c302828041018180d0806) (.step 19 (.sum 14 9 0x182e209080e203182640a202a8010814) (.sum 57 12 0x2f4d96d86fa40e5b24f0810dae098d5e37b0115f0148642b88abad80e67aa88906a8814118feeb50af80b8bd365b61be905867aa88906a880c6322db20a4e8094002fdb68ef801800000000002044c645b64149d001))) (.step 20 (.sum 16 10 0x10188000180d0806082c30282804081e180a081c) (.step 19 (.step 24 (.step 16 (.sum 60 12 0xc42caa1e4c58020000000000008220c645b64149d02813d3c56cedc802006322db20a4e81205e9b2db0df4817013d3c56cedc80e06322db20a4e80c06322db20a4e80103b7b5046c9582ebd365b61be900300062b47e7d5d80a) (.sum 62 14 0x6322db20a4e801827a78ad9db9002801dbda82364ac07406322db20a4e80101dbda82364ac08414c886ecc04a817018c8b6c8293a04828c3366e7a95002000000000000208813d3c56cedc800c034fb8cf1987009006322db20a4e814a6443766025400c018c8b6c8293a02a)) (.sum 18 8 0x4058081e08012003002070183202098082c)) (.sum 58 11 0x8642b88abad81e34a711843d600285e9b2db0df482c31916d905274048a4dae8850b28329e464cc66b1a0985e9b2db0df481c31916d9052740b80000000000102231916d905274005000bf6da3be006))))))) (.step 16 (.step 24 (.sum 60 12 0x3b7b5046c9581c0c645b64149d00106322db20a4e80e03b7b5046c958100000000000010220d5e763683ca80218c8b6c8293a0200d29c4610f5800a08aca65fa8078320463fbad42be0170c645b64149d0128c7f75a857c0030) (.sum 58 12 0x34df63cd24c008069bec79a49801c34a711843d6002ac8e67a5a8e00301a6fb1e692600406322db20a4e80e29e8fb052f20008c645b64149d0010591ccf4b51c0582e43775380281e31916d90527404800000000001022)) (.step 27 (.step 23 (.step 24 (.step 28 (.sum 59 13 0x6322db20a4e8120ba57d44230601c282347756d78083586aca59df6c00017dbc3fe32e0062b9a7c90c5bc07015cd3e4862de054000000000004110a08d1dd5b5e01c1fbdabdbe2e60142527cef5a71c034949f3bd69c701b0e27f0dfa8c7818) (.sum 18 8 0x20841017020b80814800c01032080e0081d)) (.sum 18 11 0x81c0405808200202a003006018080e02034102e040d83804)) (.step 24 (.step 29 (.sum 13 4 0x419203501503a) (.sum 61 13 0x6322db20a4e81200000000000041102190ae22aeb605c0c645b64149d0020eded411b25603a031916d90527417004f4f15b3b7208401b50fb0a2fe0490c85711575b0030009e9e2b676e40e8a30cd9b9ea5400831916d90527400c076f6a08d92b00c)) (.sum 18 10 0xa010180a800c0303602018081e02070180d040580820))) (.step 28 (.sum 58 13 0x102217a6cb6c37d2070503ff4f45be80c31916d9052740055db6454a76600605daa4e703a8054c645b64149d0122097144726660285daa4e703a8038841f72d227460085e9b2db0df48201bb6093bab0e038a07fe9e8b7d036) (.step 24 (.sum 62 14 0x18c8b6c8293a00414c886ecc04a817018c8b6c8293a0500d3ee33c661c02404f4f15b3b72003027a78ad9db9003606322db20a4e80e028c3366e7a9500201dbda82364ac08406322db20a4e81201dbda82364ac07418c8b6c8293a006a6443766025400c0000000000000822) (.sum 58 12 0x31916d9052740040000000000102234a711843d60028c645b64149d0121a6fb1e69260070d37d8f349300065ec85ed253e000869bec79a49802018c8b6c8293a0382e43775380281e0591ccf4b51c05ac8e67a5a8e0030)))))))
  h (by decide +kernel)
end G75L1z13
namespace G75L1z20
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 4)) (.var 4))) (.le (.num 0) (.add (.num 4) (.neg (.var 4)))))) (.leaf (.le (.num 0) (.var 7)))) (.branch 3 (.leaf (.le (.num 0) (.var 10))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))) (.branch 7 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 6))) (.neg (.var 9)))))) (.leaf (.le (.num 0) (.var 9)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.var 7) (.var 8)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11)))))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 2) (.var 4)))) (.leaf (.alt (.le (.num 0) (.var 2)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 4)) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 4)) (.var 8)) (.neg (.var 9))) (.var 11))) (.alt (.both (.le (.num 0) (.add (.add (.add (.neg (.var 4)) (.var 8)) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 4) (.neg (.var 8))) (.var 9)) (.neg (.var 11))))) (.both (.le (.num 0) (.add (.add (.add (.var 4) (.var 8)) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.add (.neg (.var 4)) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))))))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 1)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 11)))))) (.branch 15 (.leaf (.both (.le (.num 0) (.var 5)) (.le (.num 0) (.neg (.var 5))))) (.leaf (.le (.num 0) (.add (.add (.var 7) (.var 9)) (.neg (.var 11))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.alt (.le (.num 0) (.var 11)) (.le (.num 0) (.add (.var 8) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9)))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.neg (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.alt (.le (.num 0) (.var 11)) (.le (.num 0) (.add (.add (.neg (.num 1)) (.var 8)) (.var 11)))))))) (.branch 22 (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 7)) (.neg (.var 10)))) (.le (.num 0) (.neg (.var 3))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 9))) (.alt (.le (.num 0) (.neg (.var 11))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 11))) (.le (.num 0) (.add (.num 1) (.neg (.var 8)))))))))) (.branch 23 (.leaf (.le (.num 0) (.var 0))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 11)))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 11))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 7))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 10))) (.alt (.le (.num 0) (.add (.neg (.num 5)) (.var 8))) (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 8)))) (.le (.num 0) (.add (.add (.neg (.num 37)) (.mulL (64) (.var 0))) (.var 1)))))))))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-464046) (.var 0))) (.mulL (-44541) (.var 1))) (.mulL (-209970) (.var 2))) (.mulL (107117) (.var 3))) (.mulL (209970) (.var 5))) (.mulL (-1000003) (.var 7))) (.mulL (-93966) (.var 8))) (.mulL (-209981) (.var 9))) (.mulL (428833) (.var 10))) (.mulL (-22044) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))))) (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 6)))) (.le (.num 0) (.var 6))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 9))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 6)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 25 (.step 11 (.step 16 (.step 17 (.sum 31 11 0x6687a039c52b81602b0e0200adfd030d164208800004186e99a8023343203a2de1c040689b41919a19016) (.sum 32 11 0x8645980219a1e822086d18200d13683205bc381200000830056fe81838a5702c19a190161d68280619a1901d)) (.step 17 (.sum 31 11 0x668640778a54401056fe8183343202ce295c0b01587010345908221a26d064000020c0cd0f40708c79010) (.sum 32 11 0xd136832059e102019a1901699eed00219a1e82219a1901d0000083028a4480638a5702c056fe81802ed3012))) (.step 11 (.step 16 (.sum 32 12 0x1c52c82019a1e816251a581019a1901d0d1368323459080619a190143344280000000830056fe81838a5702c8950c802) (.sum 32 12 0x19a1901d19a1901419a1e816334428001c52c820345908060d136832056fe818a5a3900208c7901038a5702c00000830)) (.step 11 (.sum 32 12 0x19a190144a06701e38a5702c0d136832056fe81a00000830788170068b4580000693280e4428680436f7b01619a1901d) (.step 11 (.step 21 (.step 23 (.sum 12 2 0x82a82e) (.step 23 (.step 17 (.step 26 (.sum 31 12 0xadfd034d164208a84ccc0719a1901d1a26d06475588001c52b816000008306def602d2819c0b8cd0c80a2e7b0034) (.sum 31 12 0x1060344da0c8e29640719a1901de295106866864051a2c841102b0e0162de1600215bfa061c52b81608c79010)) (.sum 12 2 0x82282a)) (.step 23 (.sum 32 12 0x56fe81819a1901405bc38126ca3b02a8645981e19a1901d38a5702c000008308eb2b02e1d6828060d13683219a19001) (.step 23 (.sum 32 12 0x1c52c80e38a5702ca5a3902e02b0e01619a1901416f0b001056fe8180d13683208c79010000008303459080619a1901d) (.step 23 (.step 17 (.sum 12 2 0x82e822) (.sum 12 2 0x82282a)) (.step 23 (.step 17 (.step 26 (.sum 31 12 0xadfd034344da0c973d801a19a1901d940ce05cb2c14005c52b816345908220d26501c000020c0987600b99a19014) (.sum 31 12 0x21b4605c6687a038cd0c80a19a190013343203a000020c329ba81a04c3b01801587034d1642089c52b8160d136832)) (.sum 12 2 0x82282a)) (.step 23 (.sum 32 12 0x83019a1901d0d13683238a5702ca5a3902e19a19014056fe818b11c0016977a70001c52c80e34590806ae6b201e) (.step 27 (.sum 33 12 0xe296407015bfa0ba46a9206c19a1901d05bc380b0668640514b4720040e2920010463c80f0000020c01a26d06434590806) (.step 17 (.sum 31 12 0xe295100438a48004cd0c80a19a1901d68b21044231e40780000418056fe81816f0e02ce295c0d8689b4191c52c80e) (.sum 12 2 0x82a822)))))))))) (.step 21 (.step 18 (.sum 31 12 0x16f0e02cd16420902b7f40c0d13683238a5905466864051c52b8160e292001118f203dc52a2008000041819a1901d) (.sum 31 12 0xadfd034000020c250338121d5620001a26d065426660a9a2c840319a1901d6def602c668640502ef040138a5702c)) (.step 21 (.step 23 (.step 17 (.sum 36 12 0x31a90701d00000f83031a90701407a12181a6dc08902c195599832656c7f82221995e00002e7b00186c903902a53426501684ec1682e) (.sum 31 12 0x1a26d06542666089b7bd80b00000830940ce05417782008cd0c80e9d562000714ae058668640502b7f40d34590806)) (.step 23 (.step 17 (.step 26 (.sum 31 12 0x68b2104466864051b7bd80b19a1901d5cf60068000020c0eab10000d136832714ae0594266603a5033817056fe81a) (.sum 31 12 0x106015bfa0638a5441a38a5702c38a5901c5bc2c004cd0c80a02b0e01668b21044344da0c8cd0c80e88c79010)) (.sum 31 12 0xbbc1004e295c0b284ccc114a06702e3343203a344da0c8cd0c80a000008303aac4000d16420182b7f40d36f7b016)) (.step 23 (.sum 12 2 0x82a82e) (.step 23 (.sum 32 12 0x2b0e01608c790101c52c80e3459080638a5702ca5a3902e0000083019a1901d16f0b00119a19014056fe8180d136832) (.step 23 (.step 17 (.sum 12 2 0x82282e) (.sum 31 12 0xbbc100542666089c52b816345908060000106066864051b7bd80b056fe81a3343203b2819c0a8eab10000d136832)) (.step 23 (.step 17 (.step 26 (.sum 31 12 0x714ae058d1642088689b419056fe81a5cf60068000020c0cd0c80a4a06702e0d26501cb2c14004cd0c80e930ec017) (.sum 31 12 0x21b4605c66864051a2c841119a1e80e0987603066864004689b41900ac381aca6ea068e295c0b0000041819a1901d)) (.sum 31 12 0xa133304417782008cd0c80a34590806940ce054344da0c8000041819a1901d714ae05875588001b7bd80b056fe81a)) (.step 23 (.sum 12 5 0x82e80082a80e816) (.step 27 (.sum 33 12 0x573590010668640501a26d06419a1901d071490008231e40a80adfd05c0000083005bc380b09469603868b2100d23549036) (.step 17 (.sum 31 12 0x16f0e02c344da0c9c52b81b19a1901d68b21045e84860082b7f40c251a580e3343202838a48004000041808c7902a) (.sum 31 12 0xadfd034755880002ef04010d136832714ae06c000020c0cd0c80e99a1901468b2100cdbdec05a84ccc114a06702a)))))))))) (.step 21 (.step 18 (.sum 31 12 0x3343202953df00085bc380b251a581e68b21048000020c0e29641519a1901d1c52400215bfa061c52b8160d136832) (.sum 12 2 0x82a824)) (.sum 12 6 0x82a80480081680681e))))) (.step 16 (.sum 32 12 0xadfd0183343201484d528022bb750043343d0171a26d0325dbfe820000010300000b000714ae02c3343201d251a5812) (.step 19 (.sum 31 12 0x33432028344da0c8e296410345908260adfd030e295c0b0463c80819a1901d0000b001c52a2008cd0f40b80000830) (.step 19 (.sum 32 12 0x3343d0170adfd01884d52802334320145dbfe826714ae02c251a58122bb75004000010301a26d0320000b0003343201d) (.step 28 (.sum 13 6 0x104c80040ba0c901b038) (.sum 32 13 0x19a190141f3ff80c056fe81828a448063e7ff03800000830059e101619a1901d1f3fa001122c900802ed301299eed00238a5702c))))))))) (.step 29 (.sum 13 4 0x40540e901c80d) (.step 11 (.step 16 (.step 17 (.sum 31 12 0xadfd030cd0f40e9c52b8163459082216f0e020323a00cb74cd40119a1901d3343d018000020c0158701019a19016) (.sum 32 11 0x19a1901619a1901d056fe81805bc381219a1e8221d6828060d13680a38a5702c86459802086d182000000830)) (.step 17 (.sum 31 12 0x1060cd0f40e8463c80838a5702c0adfd03066864058647401902b0e02068b2104466864074cd0f406714a8802) (.step 19 (.sum 31 11 0x6687a088689b40538a5702c000010604368c041a2c841319a190163343203a02b0e06aa2e900104c3b018) (.step 19 (.sum 32 11 0xd13680a056fe81819a1e82219a1901d1d68280619a1901605bc381200000830086d18268645980238a5702c) (.sum 32 11 0x56fe81838a5702c19a1901619a1e82219a1901d0d13680a28a4480600000830059e102699eed00202ed3012))))) (.step 11 (.step 16 (.sum 32 12 0x3459080619a1901d38a5702c3344280019a1e816056fe8181c52c82019a190148950c80200000830251a58100d13680a) (.sum 32 12 0x19a19014a5a3900238a5702c0d13680a1c52c82019a1901d0000083019a1e8163344280034590806056fe81808c79010)) (.step 11 (.sum 32 13 0x19a190140693280c0d26503a38a5702c36f7b01619a1901d056fe81a000008300680400a44286804788170064a06701e8b458000) (.step 11 (.step 21 (.sum 13 4 0x41920aa07480c) (.step 21 (.step 30 (.step 31 (.sum 13 4 0x41540f901a80a) (.sum 13 4 0x81f203106483c)) (.step 18 (.sum 31 12 0x3343203ae295c0b0a01c000800008305148904815bfa060cd0c80a1f3ff83c1a26d0141678405b8a5440102ed3012) (.sum 31 12 0x3343202817782009c52b816056fe81a00001060dbdec05a5033812345908063343203a344da028eab10005099983c))) (.step 21 (.step 17 (.step 20 (.sum 32 13 0x19a190141d56200038a5702c4a06702a056fe81aa133303a0000083005de08222e7b002819a1901d4386303236f7b0165099980c) (.sum 12 2 0x828832)) (.sum 31 12 0x1a26d01466864051a2c840305de0802a1333044000020c0eab100038a5702c940ce05466864075b7bd80b056fe81a)) (.step 21 (.step 31 (.sum 32 13 0x1d6828060000083079b7180a19a1900138a5702c6ca3b00d8645981e19a19014056fe8188eb2b02ad947603e19a1901d05bc3812) (.step 18 (.sum 31 13 0x19a1901d0b3c202c7cffe0302b7f40c122c903200001060a2912091f3ff81f19a1901405da6024500e0005c52b816714a8802) (.sum 12 2 0x82482a))) (.sum 33 13 0x7a1218122672580a0000060c14fa070659e14e03aa9efcc1552cf52010209f70303540080041125c0b2a7c140b19e14e0184ce4b01d))))) (.step 32 (.step 16 (.sum 33 13 0x56fe81852d1c8100668640512cc860143459080644a890000e295c0b000001060ae6b20105179580b866864076254320808950c80d) (.sum 13 6 0x1041040405205d01a800)) (.step 20 (.sum 32 13 0x56fe8181c52c80c345908280f3f603219a1901402b0e0161c5270010000083019a1901d38a5702c38a5904008c79010a5a39002) (.sum 12 2 0x828832)))))))))
  h (by decide +kernel)
end G75L1z20
namespace G75L1z22
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 8)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 4 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 4))) (.var 7))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 4))) (.neg (.var 7)))))) (.leaf (.le (.num 0) (.var 7)))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.add (.var 5) (.var 6)))) (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 5)) (.mulL (2) (.var 6))) (.mulL (-4) (.var 8))) (.neg (.var 9))))) (.leaf (.le (.num 0) (.var 1))))) (.branch 9 (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 8))))) (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.var 6) (.neg (.var 7))) (.var 9))) (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 7)) (.neg (.var 9)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-4) (.var 2)) (.var 5)) (.var 7)))))))) (.branch 17 (.branch 14 (.branch 12 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 2)) (.var 7))))) (.branch 13 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-464046) (.var 0))) (.mulL (-44541) (.var 1))) (.mulL (839880) (.var 2))) (.mulL (107117) (.var 3))) (.mulL (-1000003) (.var 5))) (.mulL (-93966) (.var 6))) (.mulL (-209981) (.var 7))) (.mulL (428833) (.var 8))) (.mulL (-22044) (.var 9))))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 4)))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))))))) (.branch 20 (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.add (.num 1) (.var 6)) (.neg (.var 7)))) (.le (.num 0) (.add (.add (.neg (.num 2)) (.neg (.var 6))) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 2))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 6))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 11 (.step 14 (.sum 31 10 0x2b7f40702b1380868b2102c0ac38048463c8050000081a1a26d03866864052bd47c0038a57018) (.step 15 (.sum 13 4 0x404201203c807) (.step 16 (.sum 31 11 0xa2912059c52b80c059e10120000103415bfa0381769806714a8800245920399a190081f3ff80f1f3ff806) (.sum 31 10 0x689b402520a90002cf340401678404817698060000081a5148902ce295c060f9ffc0a056fe80e)))) (.step 16 (.sum 32 10 0xd13680438a57018059e10121f3ff81666864020056fe80e0000081a99eed00002ed300c28a44802) (.step 17 (.sum 31 10 0xf9ffc0a059e101251489044000020682b7f4071679a0201a26d0080bb4c031c52b80c520a9000) (.step 18 (.step 19 (.sum 14 7 0x8022012020201c8144098822) (.step 20 (.sum 32 11 0x59e101287c240001f3ff8060000081a02ed300c1677b802056fe80e38a5701866864028122c90103e7ff026) (.sum 32 10 0x56fe80e08c790248950c800345908020000081a0d1368042de32028251a581438a5701802b0e012))) (.step 20 (.sum 32 10 0x84d528000000101a2a7c18122bb75022251a580c0adfd00e1a26d004714ae018cd0c80285dbfe824) (.step 21 (.sum 14 7 0x82240aa028201c8022010814) (.step 22 (.sum 15 8 0x3004204a011080c305820188150810) (.sum 32 11 0x2b0e012056fe80e0000081a19a1901408c7902c02b1380694c990000a623004345908020562702a38a57018))))))))
  h (by decide +kernel)
end G75L1z22
namespace G75L1z23
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 4)) (.var 5))) (.le (.num 0) (.add (.num 4) (.neg (.var 5)))))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.var 13))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 8))) (.neg (.var 13))))) (.leaf (.le (.num 0) (.var 4)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 7))) (.var 12))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 7))) (.neg (.var 12))))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 8)) (.mulL (2) (.var 9))) (.mulL (-4) (.var 13))) (.neg (.var 14))))) (.branch 9 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.var 3) (.var 5)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 2)) (.mulL (31) (.var 8))) (.mulL (-8) (.var 9))) (.mulL (4) (.var 14)))))) (.branch 13 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 9) (.mulL (-4) (.var 11))) (.neg (.var 12))) (.var 14))) (.le (.num 0) (.add (.add (.add (.neg (.var 9)) (.mulL (4) (.var 11))) (.var 12)) (.neg (.var 14)))))) (.leaf (.both (.le (.num 0) (.add (.var 6) (.mulL (-32) (.var 10)))) (.le (.num 0) (.add (.neg (.var 6)) (.mulL (32) (.var 10)))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 5)) (.var 6)))) (.branch 16 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 6))) (.var 12)) (.var 14))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 6))) (.neg (.var 12))) (.neg (.var 14)))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (2) (.var 12))) (.mulL (-4) (.var 13))) (.neg (.var 14))))))) (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-464046) (.var 0))) (.mulL (-44541) (.var 2))) (.mulL (-209970) (.var 3))) (.mulL (107117) (.var 4))) (.mulL (209970) (.var 6))) (.mulL (-1000003) (.var 8))) (.mulL (-93966) (.var 9))) (.mulL (-209981) (.var 12))) (.mulL (428833) (.var 13))) (.mulL (-22044) (.var 14)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 20) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 21)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 11)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 14))))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.add (.num 32) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 33)) (.var 6)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 7))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 19 (.sum 32 13 0x19a1e81e19a1e81019a190120d13680a0000082419a2401cb3707000056fe81416f1080e276b180438a57022353f00022269a026) (.step 20 (.step 21 (.step 22 (.step 23 (.sum 16 8 0x101c08190810081e2028102e08268000) (.step 24 (.sum 31 13 0x7a121802714ae0442de1c098cd0c809056fe81468b2105800002090cd0c8008cd0c81e1a26d014287fa0c066864080cd1202e) (.step 25 (.step 26 (.sum 13 5 0x83281a207d05c830) (.sum 14 9 0x100a40d081e80a081980a88264034810)) (.sum 31 14 0xcd0c80909e4002e05da403215bfa050bc6f4166479c0021a26d014334320c8399640738a570221769005033432078000041219a19001)))) (.sum 17 12 0xc0f0e0b30000502a14068c07080501806080c820383020280a)) (.step 24 (.step 27 (.sum 33 15 0x1085a0203ad0500c38a570220463b00d86686404a31d8006c2269a02a0cd0c800821b460780b78701c1134d00c4322cc01015bfa05010da302000000824) (.sum 34 14 0x66864007344800360000020902cb0a830015bfa05805de08020d164201819a1e8100e295c08819a1901206687a07836f7b0260344da02819a2401a)) (.step 22 (.sum 31 15 0x4f2000ab23ce00119a190010adfd0281ccb2038cd0c809178de82c000010480cbda029c52b8110bb4802813c800180bb4806466864080cd0c81e) (.step 25 (.step 27 (.sum 19 10 0x4070201b020640e0b0080f8402805061000d80c0301019) (.sum 35 15 0x1dac0000d82edff40f0000028241004fa02489ba92008271ac403089a680280365f10280b787a0382edff40802269a019076b000342009f40048d9d981104161080a)) (.sum 31 14 0x1c52b811056fe814078bd00c66864004cd0c8090cd0c83266890050344da02acb4d4010000082419a1903c3b5800c0668900c8c24c80e))))) (.step 27 (.step 28 (.sum 35 15 0x1c52a204316fd380002de1c028191e7003800000209002b7f40a280a8c0380334320245359f20283d090c100714a881e0714ae04402de1c060a02a30069b3ef5804) (.sum 40 16 0x1190af002808027d000107bce8001b1eee60f802f79d00003611b3b300220022ca801008027d00120416f4a020041610800c0199276814000002802404642bc0180019d11816082c2100380022ca801e)) (.sum 33 14 0x153e0a0444ce4b0128138001b09ce8e02a799170041134d020267258008a9f060402269501c136538060827dc0a000006090102700342a7c181e))))
  h (by decide +kernel)
end G75L1z23
namespace G75L2z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 6)))))) (.branch 3 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 2))) (.var 5))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 2))) (.neg (.var 5)))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 3)) (.mulL (2) (.var 4))) (.mulL (-4) (.var 6))) (.neg (.var 7)))))) (.branch 7 (.leaf (.le (.num 0) (.add (.var 1) (.neg (.var 6))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.var 7))) (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.neg (.var 7))))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 0)) (.var 3)) (.var 5)))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (168) (.var 0))) (.mulL (-17) (.var 1))) (.mulL (-42) (.var 3))) (.mulL (-21) (.var 4))) (.mulL (-21) (.var 5))) (.mulL (84) (.var 6))) (.mulL (4) (.var 7)))))) (.branch 11 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))))) (.branch 14 (.branch 13 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 2)))) (.le (.num 0) (.var 2))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 10 (.step 11 (.sum 19 8 0xd01c7e041940b4c00c0c0281a020640501812) (.step 12 (.sum 19 8 0x30241a038cc0b060143f02130060640506808) (.step 13 (.sum 13 4 0x402406900e808) (.step 14 (.sum 14 8 0x6052018205880e202981c201901a) (.step 15 (.sum 19 9 0x5401e01024440595001088060401e32071f8001101a) (.sum 19 8 0x7f000980400c093401e3302c1a03a60010c80a)))))) (.step 15 (.sum 20 8 0x4c014fc01e01812328020680e0c80a260081980c) (.sum 18 8 0x3202b280206049980c98043401e98050680e)))
  h (by decide +kernel)
end G75L2z02
namespace G75L2z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 8)) (.var 3))) (.le (.num 0) (.add (.num 8) (.neg (.var 3)))))) (.leaf (.le (.num 0) (.var 6)))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 11))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2)))))) (.branch 7 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 5))) (.var 10))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 5))) (.neg (.var 10)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 11))) (.neg (.var 12)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 1) (.var 3))))) (.branch 11 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (-8) (.var 9))) (.neg (.var 10))) (.var 12))) (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.mulL (8) (.var 9))) (.var 10)) (.neg (.var 12)))))) (.leaf (.both (.le (.num 0) (.add (.var 4) (.mulL (-64) (.var 8)))) (.le (.num 0) (.add (.neg (.var 4)) (.mulL (64) (.var 8)))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 3)) (.var 4)))) (.leaf (.le (.num 0) (.add (.var 2) (.neg (.var 11)))))) (.branch 15 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 4))) (.var 10)) (.var 12))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 4))) (.neg (.var 10))) (.neg (.var 12)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 10))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 2))) (.mulL (4) (.var 4))) (.mulL (5) (.var 6))) (.mulL (4) (.var 10))) (.mulL (-5) (.var 12)))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-21) (.var 1))) (.mulL (-17) (.var 2))) (.mulL (21) (.var 4))) (.mulL (-42) (.var 6))) (.mulL (-21) (.var 7))) (.mulL (-21) (.var 10))) (.mulL (84) (.var 11))) (.mulL (4) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 9)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 40) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 41)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 5))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 46) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 47)) (.var 10)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 39) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 40)) (.var 7))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 82) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 83)) (.var 12))))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.num 64) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 65)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 0)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 5)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 19 (.step 20 (.sum 20 12 0x540040880d1301c0a8121f8261500ed1800130101b818110282a00600822) (.step 21 (.sum 19 11 0x3a0985408008221502420010540e0c80e93000420a8540c08808) (.step 22 (.step 23 (.sum 16 9 0x81c080e0810102e380410181806082c8000) (.step 24 (.step 25 (.sum 19 12 0x370115001854060a81c2a0243a0cbf015010222a05c54004a8140a810) (.step 26 (.sum 13 7 0x207501103441820c9019028) (.sum 14 8 0x204081c2039026e01103420b1806))) (.sum 17 12 0x74072a032a025882aa800aa0c150381022a81468019004db808))) (.sum 17 11 0x408a20115001d0032009aa024e80e5408620a95058a81c)))) (.step 26 (.step 20 (.step 21 (.step 27 (.sum 17 12 0xc000060a8501a2004080a940a0506c80240407060406030181c) (.step 28 (.sum 16 11 0x80a080d8000081010281038080e2004081c182a1018) (.step 29 (.sum 19 13 0x23838a8075d0090540e2a0020801a200a00811150011a06c3a054540815012) (.sum 17 12 0xc15140a03020181c080a8a0345015800040120c060101c203a)))) (.sum 19 13 0x298005400c22036a01211028010442a048540a868182a04cfc0a844080881c)) (.step 28 (.step 27 (.step 22 (.step 30 (.sum 16 8 0x102c081c0826081580000810403c1018) (.sum 18 12 0x8c0a0a80102088e8384603060062a0d1a00824038a8121c053803c)) (.sum 18 10 0x8038a8120208a201a3c008a8012a0d0a82c660d86826)) (.step 21 (.sum 19 11 0x420a85408088361d0702a048540c0c80e1000802088540e49800) (.sum 17 12 0xa81454006a024a81074072a033400d882a401c2a073706c1022))) (.step 30 (.sum 19 12 0x2a0025e0e0540a8400e2a0240408854080a81c22035500f1980351002) (.step 22 (.sum 19 12 0x1506802088641c0a8122a00408054801243028320582a0050c062a01a) (.step 27 (.sum 19 11 0x660086407328360d02806089a01e2602c3f0687e04a600d1f801) (.step 31 (.sum 19 12 0x7e004a8018441b0a80101044320f91c1a2182c1502832076a01e0a812) (.sum 20 12 0x2601c87800740242180e178180e8152a83634812028224c006508022603e))))))) (.step 32 (.sum 18 3 0x834801000817) (.sum 23 13 0x5080202f02c08603af002002601c04c02003a054260030348010e804800a0881a40902a808)))) (.step 20 (.step 26 (.step 33 (.step 34 (.sum 19 13 0xa81415002380100c081104401044220340c0e0e01e15025500903c1a07002) (.sum 19 12 0x4706854008640e8a814540348603054090082286088321085400d4024)) (.step 34 (.sum 17 10 0x7015800014030a0712088280404100c060901a2842) (.step 27 (.sum 19 12 0x50402a052a01211836290685811054090a8011601802089500d08802) (.sum 19 10 0x5409088141106c2a0d044010082215003100904c0f0100e)))) (.step 32 (.sum 18 3 0x834801000817) (.sum 19 10 0x80b0180d8008002018040803028010380602814020081e))) (.step 32 (.sum 23 13 0x1f81204c00401a050260147e004003f0020fe0681300601f81706804803203806403001822) (.sum 21 12 0x1f8095001007e00203022220030880701d03c05016198040880403f01c55002))))
  h (by decide +kernel)
end G75L2z03
namespace G75L2z10
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 8)) (.var 2))) (.le (.num 0) (.add (.num 8) (.neg (.var 2)))))) (.branch 2 (.leaf (.le (.num 0) (.var 5))) (.leaf (.le (.num 0) (.var 9))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 9))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1)))))) (.branch 6 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 4))) (.var 8))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 4))) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.var 8)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.var 5) (.var 6)))) (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 5)) (.mulL (2) (.var 6))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 2)))))) (.branch 12 (.branch 11 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 2)) (.neg (.var 6))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 2)) (.var 6)) (.neg (.var 8))) (.var 10))) (.alt (.both (.le (.num 0) (.add (.add (.add (.neg (.var 2)) (.var 6)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 2) (.neg (.var 6))) (.var 8)) (.neg (.var 10))))) (.both (.le (.num 0) (.add (.add (.add (.var 2) (.var 6)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 2)) (.neg (.var 6))) (.var 8)) (.neg (.var 10)))))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (-8) (.var 7))) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.mulL (8) (.var 7))) (.var 8)) (.neg (.var 10))))))) (.branch 13 (.leaf (.both (.le (.num 0) (.var 3)) (.le (.num 0) (.neg (.var 3))))) (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 8)) (.neg (.var 10))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 6) (.var 10))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.neg (.var 10))))))) (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.add (.neg (.num 1)) (.var 6)) (.var 10)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.neg (.var 9)))) (.le (.num 0) (.neg (.var 1)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 10))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.add (.num 1) (.neg (.var 6))))))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-0xc645b64149d) (.var 0))) (.mulL (0xd29c4610f58) (.var 1))) (.mulL (0xbd365b61be9) (.var 3))) (.mulL (-35137115693750) (.var 5))) (.mulL (-0xc645b64149d) (.var 6))) (.mulL (-0xc645b64149d) (.var 8))) (.mulL (54500678193780) (.var 9))) (.mulL (2725033909689) (.var 10)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 4))))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 4)))) (.le (.num 0) (.var 4)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 7)))) (.le (.num 0) (.var 7))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 7)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 6) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 4))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 21 (.step 10 (.step 15 (.sum 57 9 0x3b7b5046c9580e0000000000041404f4f15b3b72040c645b64149d01888b159d78300029e9e2b676e400f17a6cb6c37d2064c645b64149d028694e23087ac02a) (.step 17 (.sum 57 9 0x694e23087ac02a0000000000041404f4f15b3b72040c645b64149d03d3d3c56cedc802231916d9052740a222c5675e0c0008bd365b61be90323b7b5046c9580e) (.step 17 (.sum 58 9 0x10280eded411b2560898c8b6c8293a00631916d905274078d29c4610f5802a18c8b6c8293a040bd365b61be901931916d9052740526272cfead04802) (.step 22 (.step 23 (.sum 56 9 0x694e23087ac02a29c096fcd9082cb271f0d45c082e4f4f15b3b72022000000000008286322db20a4e81e5e9b2db0df48196322db20a4e8106322db20a4e814) (.sum 58 9 0x82804f4f15b3b720405e9b2db0df481918c8b6c8293a0783b7b5046c9582e4f4f15b3b720018694e23087ac02a18c8b6c8293a052016900ed28d802)) (.sum 57 9 0x694e23087ac02a31916d9052740a17a6cb6c37d20678bdb614cbf005813d3c56cedc81031916d9052740f0eded411b256038000000000010513d3c56cedc8006))))) (.step 10 (.step 14 (.sum 57 10 0x18c8b6c8293a01dc5edb0a65f800231916d9052740918c8b6c8293a050bd365b61be9032694e23087ac02a0000000000041413d3c56cedc80718c8b6c8293a0018c8b6c8293a006) (.sum 58 10 0x20a18c8b6c8293a0061a5388c21eb00a86322db20a4e814854f319685a80085e9b2db0df48191dbda82364ac0386322db20a4e81213d3c56cedc8070c645b64149d000)) (.step 10 (.sum 58 10 0x1a5388c21eb00a8000000000008281dbda82364ac0685e9b2db0df481918c8b6c8293a048c645b64149d00018c8b6c8293a0518c8b6c8293a006854f319685a80084f4f15b3b7200c) (.step 10 (.step 15 (.sum 57 9 0x4f4f15b3b7200c34a711843d601518c8b6c8293a0500000000000105088b159d7830002c645b64149d00f17a6cb6c37d2064c645b64149d02476f6a08d92b01a) (.step 16 (.sum 57 9 0x694e23087ac02a2f4d96d86fa40ce322db20a4e80809e9e2b676e403c76f6a08d92b01a31916d905274090000000000020a0c645b64149d02888b159d7830002) (.sum 58 9 0xc645b64149d01e18c8b6c8293a0485e9b2db0df48196322db20a4e8018694e23087ac02a0000000000020a076f6a08d92b02018c8b6c8293a0528c3366e7a95002))) (.step 14 (.step 22 (.sum 56 8 0x6322db20a4e815b271f0d45c081c000000000008286322db20a4e8105e9b2db0df481929c096fcd9082c6322db20a4e812694e23087ac02a) (.sum 57 9 0x1c5edb0a65f802c6322db20a4e8070000000000020a0bd365b61be9032694e23087ac02a27a78ad9db900e18c8b6c8293a048c645b64149d02b8c8b6c8293a006)) (.step 22 (.step 17 (.sum 57 9 0x828c645b64149d01118c8b6c8293a0551162b3af0600046322db20a4e8123b7b5046c9580717a6cb6c37d2064d29c4610f580544f4f15b3b7201c) (.step 17 (.sum 56 8 0x694e23087ac02a29c096fcd9082c00000000000828b271f0d45c08226322db20a4e8125e9b2db0df48196322db20a4e8156322db20a4e810) (.step 23 (.sum 56 9 0xb271f0d45c082229c096fcd9082c6322db20a4e8155e9b2db0df4819694e23087ac02a6322db20a4e812b271f0d45c082e6322db20a4e81000000000000828) (.step 24 (.sum 13 6 0x10548224002055017030) (.sum 58 11 0x6322db20a4e81218c8b6c8293a028062b47e7d5d82a18c8b6c8293a0053d3c56cedc800617a6cb6c37d2066016900ed28d80231916d9052740c0000000000008280eded411b2560b813d3c56cedc810))))) (.sum 58 9 0x4f4f15b3b7201c854f319685a80b06322db20a4e81218c8b6c8293a0545e9b2db0df48191dbda82364ac038694e23087ac02a6322db20a4e801800000000000828))))))) (.step 25 (.sum 13 4 0x8192031016808) (.step 26 (.step 27 (.step 28 (.step 14 (.step 18 (.sum 15 9 0x8171010203840588242070201201a081c) (.sum 12 2 0x82482a)) (.sum 15 6 0x201a081c1010205c4059038)) (.step 10 (.sum 12 2 0x814836) (.step 10 (.step 14 (.sum 57 10 0x9e9e2b676e4038c645b64149d00031916d9052740a1a5388c21eb0020c645b64149d0245e9b2db0df481900000000000414717b6c2997e00098c8b6c8293a01d8c8b6c8293a006) (.sum 58 10 0x18c8b6c8293a04a153cc65a16a00218c8b6c8293a0518c8b6c8293a0060000000000020a04f4f15b3b7201c1dbda82364ac038c645b64149d00017a6cb6c37d2064694e23087ac008)) (.step 10 (.sum 57 11 0x5da7a6bcaa1800827a78ad9db90280da87d8517f02a13d3c56cedc80817a6cb6c37d2065dbda82364ac0700000000000082876f6a08d92b0031dbda82364ac028c645b64149d02427a78ad9db9001) (.step 10 (.sum 57 11 0x18c8b6c8293a04aed3d35e550c0040da87d8517f02a13d3c56cedc8080000000000020a0eded411b2560145e9b2db0df481976f6a08d92b01c13d3c56cedc8005dbda82364ac00c13d3c56cedc814) (.step 16 (.sum 56 11 0x88b159d783000227a78ad9db90100da87d8517f02a000000000008285e9b2db0df4819eded411b25603813d3c56cedc814eded411b2560206322db20a4e81276f6a08d92b00a76f6a08d92b001) (.step 18 (.sum 58 11 0xc645b64149d001a30cd9b9ea540086322db20a4e812173de4ce33c40a86322db20a4e8141dbda82364ac0818c8b6c8293a0380000000000020a05e9b2db0df481931916d9052740298c8b6c8293a024) (.sum 12 2 0x82482a)))))))) (.step 14 (.sum 58 10 0x2c9c7c3517020706322db20a4e8100a7025bf36420185e9b2db0df4819c645b64149d00d06322db20a4e81718c8b6c8293a0d8000000000008280a7025bf3642010694e23087ac008) (.step 28 (.sum 15 6 0x40e1038102e2020405c034) (.step 18 (.sum 57 10 0x27a78ad9db90206322db20a4e80a9e9e2b676e401231916d9052740e38bdb614cbf00046322db20a4e8361dbda82364ac07018ad1f9f576020000000000010505e9b2db0df4819) (.sum 12 2 0x82482a))))) (.step 10 (.step 15 (.sum 56 11 0xda87d8517f02a76f6a08d92b00a6322db20a4e8149e9e2b676e4034eded411b25601e27a78ad9db9010eded411b25603288b159d78300020000000000082813d3c56cedc8165e9b2db0df4819) (.step 16 (.sum 56 10 0x694e23087ac00888b159d78300026322db20a4e81413d3c56cedc8169e9e2b676e403427a78ad9db90105e9b2db0df4819eded411b25602076f6a08d92b01e00000000000828) (.step 18 (.sum 58 10 0xa30cd9b9ea54008000000000008286322db20a4e80905e9b2db0df481918c8b6c8293a050694e23087ac00818c8b6c8293a05876f6a08d92b02031916d90527407b1916d905274034) (.sum 12 2 0x82a824)))) (.step 10 (.sum 15 4 0x3000205a01a0814) (.step 10 (.sum 58 11 0xc645b64149d0006322db20a4e801876f6a08d92b01a0000000000020a019ff0d54c3a00813d3c56cedc80285e9b2db0df481918c8b6c8293a0509e9e2b676e4032854f319685a80086322db20a4e812) (.step 10 (.step 19 (.sum 13 4 0x81920a9014826) (.step 19 (.step 16 (.sum 57 9 0x694e23087ac0084458acebc180010000000000020a31916d9052740406322db20a4e81227a78ad9db90131dbda82364ac068bd365b61be90326322db20a4e814) (.step 18 (.sum 58 9 0x5e9b2db0df481918c8b6c8293a0486322db20a4e8146322db20a4e8090694e23087ac00831916d90527409876f6a08d92b0200000000000020a28c3366e7a95002) (.sum 12 2 0x82a824))) (.step 19 (.step 15 (.sum 57 10 0xc645b64149d0298c8b6c8293a0322f4d96d86fa40cb1916d905274028b9ef26719e20546322db20a4e8127fd3fd328ad8010000000000020a0eded411b25604d8c8b6c8293a01e) (.step 18 (.sum 58 9 0x76f6a08d92b02618c8b6c8293a0486322db20a4e814a30cd9b9ea54008000000000008286322db20a4e80905e9b2db0df481931916d905274078694e23087ac008) (.sum 12 2 0x82482a))) (.step 19 (.step 16 (.sum 57 9 0x694e23087ac00831916d9052740a18c8b6c8293a04b1916d905274040000000000008282f4d96d86fa40c93d3c56cedc80998c8b6c8293a03439624423cbe002) (.sum 12 2 0x826820)) (.sum 14 9 0x38046018814200080a609882a40c8810))))) (.sum 15 4 0x1000205601a0816))))))))
  h (by decide +kernel)
end G75L2z10
namespace G75L2z13
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 8)) (.var 3))) (.le (.num 0) (.add (.num 8) (.neg (.var 3)))))) (.branch 2 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 11))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 11))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2)))))) (.branch 6 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 5))) (.var 10))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 5))) (.neg (.var 10)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 11))) (.neg (.var 12)))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 0))) (.branch 9 (.leaf (.le (.num 0) (.add (.var 1) (.var 3)))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (-8) (.var 9))) (.neg (.var 10))) (.var 12))) (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.mulL (8) (.var 9))) (.var 10)) (.neg (.var 12)))))))) (.branch 12 (.branch 11 (.leaf (.both (.le (.num 0) (.add (.var 4) (.mulL (-64) (.var 8)))) (.le (.num 0) (.add (.neg (.var 4)) (.mulL (64) (.var 8)))))) (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 3)) (.var 4))))) (.branch 13 (.leaf (.le (.num 0) (.add (.var 2) (.neg (.var 11))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 4))) (.var 10)) (.var 12))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 4))) (.neg (.var 10))) (.neg (.var 12)))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 10))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-0xc645b64149d) (.var 1))) (.mulL (0xd29c4610f58) (.var 2))) (.mulL (0xbd365b61be9) (.var 4))) (.mulL (-35137115693750) (.var 6))) (.mulL (-0xc645b64149d) (.var 7))) (.mulL (-0xc645b64149d) (.var 10))) (.mulL (54500678193780) (.var 11))) (.mulL (2725033909689) (.var 12))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))))) (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 5)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 65) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 66)) (.var 4)))))))) (.branch 25 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 45) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 46)) (.var 10)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 41) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 42)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.num 23) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 24)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 9)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.num 22) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 23)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 0))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 16 (.step 17 (.step 18 (.sum 16 10 0x800020041016081a1820081c0822180b3024080e) (.step 19 (.sum 59 12 0x2c9c7c35170203565942bd1594e000f7d723d19c440814692df8cd6f0028aca65fa807804c22b2997ea01e04cb271f0d45c08072c9c7c35170201827a78ad9db900183c2ff7b744ee0580000000000140f4d84e727bd5e020) (.step 20 (.sum 56 12 0x13d3c56cedc8129e9e2b676e4026eded411b25601827a78ad9db900c0000000000081e6322db20a4e8106322db20a4e80176f6a08d92b00a5e9b2db0df482888b159d7830002eded411b256024e044c3960d7020) (.step 21 (.sum 18 3 0x82802056002a) (.sum 59 12 0x18c8b6c8293a0200591ccf4b51c0500000000000080f069bec79a49800e1a6fb1e6926000c5ec85ed253e00081721bba9c0140e591ccf4b51c002a0c645b64149d0181a6fb1e692600686322db20a4e8008d29c4610f58020))))) (.sum 57 11 0x1a6fb1e69260068c645b64149d018d37d8f349300060b2399e96a380b1a6fb1e692600380000000000203d7b217b494f80221721bba9c0140e050305eaa9940058c8b6c8293a020d29c4610f58020)) (.step 22 (.step 23 (.step 17 (.sum 16 9 0x1016081a080e2004080c8000082c1822102e) (.step 18 (.step 19 (.sum 17 12 0x1c020c05b0000080c140586068a04880260c070a02020261806) (.sum 16 10 0x100c700408124026282e081a300610168000080e)) (.sum 57 12 0x67aa88906a88121abc6f6022be0218c8b6c8293a0020000000000101e2f4d96d86fa4072190ae22aeb60318c8b6c8293a0216c93c20436b8222f4d96d86fa40d4002fdb68ef8018cf551120d51014463fbad42be02e))) (.step 19 (.step 24 (.sum 59 12 0x3fe9fe99456c00417a6cb6c37d206843215c455d6c098c645b64149d0106322db20a4e80610c85711575b00982f4d96d86fa40714c886ecc04a82e1a5388c21eb001007a60bfe94140b00000000000080f0c645b64149d001) (.sum 17 10 0x301c080c141620098202780000c0d06018602c3830)) (.step 21 (.sum 62 11 0x11162b3af060002027a78ad9db90048013d3c56cedc80c00000000000040780c645b64149d001031916d9052740400d29c4610f58008bd365b61be9000a80b271f0d45c081c02f4d96d86fa40544f4f15b3b720026) (.sum 19 8 0x101c020700c16010140100d000a8040d02804)))) (.step 25 (.step 20 (.step 24 (.sum 57 11 0xeded411b2560691594cbf500f058d29c4610f580080000000000080f0eded411b256039abcec6d07950058c8b6c8293a03031916d9052740631916d9052740418c8b6c8293a002463fbad42be028) (.step 26 (.sum 17 12 0x14040404c602c3830c000200d0301c50320406060183034280b) (.step 27 (.sum 13 4 0x41640d9016808) (.step 28 (.step 21 (.sum 63 14 0xa644376602540a8076f6a08d92b01b031916d90527400c018c8b6c8293a004031916d90527409013d3c56cedc800a04f4f15b3b72006d4c886ecc04a800a800000000000040f00d3ee33c661c02000c645b64149d0200c645b64149d00d014619b373d4a8010076f6a08d92b038) (.sum 18 3 0x814020a2002a)) (.step 19 (.sum 17 12 0x14040606b0000183808098c058501638300c03140c9004c080c) (.sum 57 12 0x31916d9052740809e9e2b676e4030c645b64149d0029e9e2b676e40263b7b5046c95805036a1f6145fc081dbda82364ac00c13d3c56cedc8122f4d96d86fa4145da7a6bcaa180080000000000103ceded411b256036)))))) (.step 21 (.sum 18 3 0x2002a020540828) (.sum 19 10 0x4030081c030100405018190180b05009000a804070081a))) (.step 26 (.sum 58 13 0x101e31916d905274004176a939c0ea0131bb6093bab0e0305e9b2db0df481a2097144726660215db6454a76600631916d905274040bb549ce0750034281ffa7a2df40ca107dcb489d1802140ffd3d16fa0285e9b2db0df480e) (.step 21 (.sum 61 13 0x1769e9af2a86002bd365b61be9001501dbda82364ac0280bd365b61be902a0eded411b256006006d43ec28bf810009e9e2b676e40300c645b64149d020013d3c56cedc812031916d90527400800000000000207813d3c56cedc80680eded411b256032) (.sum 59 12 0x18c8b6c8293a0020b90ddd4e00a07069bec79a4980030164733d2d47014b2399e96a3800541a6fb1e6926003831916d905274060d29c4610f580082f642f6929f00041a6fb1e692600680000000000080f0c645b64149d010))))))
  h (by decide +kernel)
end G75L2z13
namespace G75L2z22
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 4))) (.branch 2 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 4))) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2))))))) (.branch 5 (.branch 4 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 3))) (.var 6))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 3))) (.neg (.var 6)))))) (.leaf (.le (.num 0) (.var 6)))) (.branch 6 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 4)) (.mulL (2) (.var 5))) (.mulL (-4) (.var 7))) (.neg (.var 8))))) (.leaf (.le (.num 0) (.var 0)))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.add (.var 2) (.neg (.var 7))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.var 5) (.neg (.var 6))) (.var 8))) (.le (.num 0) (.add (.add (.neg (.var 5)) (.var 6)) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-8) (.var 1)) (.var 4)) (.var 6)))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-33337) (.var 0))) (.mulL (1284072) (.var 1))) (.mulL (-2701) (.var 2))) (.mulL (-1000003) (.var 4))) (.mulL (-35516) (.var 5))) (.mulL (-160535) (.var 6))) (.mulL (176027) (.var 7))) (.mulL (-35509) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))))) (.branch 13 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 3)))) (.le (.num 0) (.var 3)))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 11 (.sum 33 9 0x4075a80e061aac060000060507ef0e02c0d01301099b6f4000340e8020000070143ac7b812) (.step 12 (.sum 13 4 0x4022022030807) (.step 13 (.sum 33 10 0x3029d63dc01ad755a400123224058186ab01847cb580647cb580c101d6a0081a0260200000380a) (.sum 33 9 0xc35580c007e9c0b101d6a00acdbfe0000000380a340e800d0000060508f96b0240d013010))))
  h (by decide +kernel)
end G75L2z22
namespace G75L2z23
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 8)) (.var 4))) (.le (.num 0) (.add (.num 8) (.neg (.var 4)))))) (.branch 2 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 12))))) (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 12))))) (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 6))) (.var 11))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 6))) (.neg (.var 11))))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 12))) (.neg (.var 13))))) (.branch 8 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 2) (.var 4)))))) (.branch 10 (.leaf (.le (.num 0) (.var 1))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 1)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 13))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (-8) (.var 10))) (.neg (.var 11))) (.var 13))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.mulL (8) (.var 10))) (.var 11)) (.neg (.var 13)))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.both (.le (.num 0) (.add (.var 5) (.mulL (-64) (.var 9)))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL (64) (.var 9)))))) (.branch 14 (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 4)) (.var 5)))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 5))) (.var 11)) (.var 13))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 5))) (.neg (.var 11))) (.neg (.var 13)))))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 11))) (.mulL (-4) (.var 12))) (.neg (.var 13))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.mulL (4) (.var 5))) (.mulL (5) (.var 7))) (.mulL (4) (.var 11))) (.mulL (-5) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-33337) (.var 1))) (.mulL (-160509) (.var 2))) (.mulL (-2701) (.var 3))) (.mulL (160509) (.var 5))) (.mulL (-1000003) (.var 7))) (.mulL (-35516) (.var 8))) (.mulL (-160535) (.var 11))) (.mulL (176027) (.var 12))) (.mulL (-35509) (.var 13)))))))) (.branch 21 (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 10))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 6))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.num 45) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 46)) (.var 8)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 42) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 43)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.num 1)) (.var 12))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.sum 34 13 0x1a3040173460800902d9f281a05163a04861f788108990c00080000282211f2d607017eed00c02ed3e01847cb580e42c06e00001a60808) (.step 19 (.step 20 (.step 21 (.sum 16 10 0x180b0806080e081c101a8000081e30282804182a) (.step 22 (.sum 37 14 0x79925004800000082203a9e381600e70320a80272fd02001397e80100208e40951cc1800980a398303201a52480e00e5b1810006949207002af9b00c079925016) (.step 23 (.sum 16 8 0x80e80000806081c2804182e081e101a) (.step 24 (.sum 34 13 0x455a81c0000020880054682a01156a0380aec98190104720487a1218020115780b2bb26002603d0c40b81397e801055f360c01397e810) (.sum 38 14 0x9cbf40009800c21481406697700c0002a3400b02464480781c6f7e8020272fd00040146cf812020ee500580054680280272fd004009cbf40191077280090000004022))))) (.sum 36 14 0x3ac7b810047cb580aeb1ee002600c35581200d0130160680980241aeab480200000182203ac7b81904075a80603ac7b80100000380c048c8900808f96b028)) (.sum 32 13 0x1397e810005468080411c81204a468040addf80e045d601e02240818000008226f33e8020addf81c890200261397e801022af00c)))
  h (by decide +kernel)
end G75L2z23
namespace G75L3z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 16)) (.var 4))) (.le (.num 0) (.add (.num 16) (.neg (.var 4)))))) (.leaf (.le (.num 0) (.var 7)))) (.branch 3 (.leaf (.le (.num 0) (.var 12))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 12))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3)))))) (.branch 7 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 6))) (.var 11))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 6))) (.neg (.var 11)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 12))) (.neg (.var 13)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 2) (.var 4))))) (.branch 11 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 1)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 13))))))) (.branch 14 (.branch 13 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (-16) (.var 10))) (.neg (.var 11))) (.var 13))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.mulL (16) (.var 10))) (.var 11)) (.neg (.var 13)))))) (.leaf (.both (.le (.num 0) (.add (.var 5) (.mulL (-128) (.var 9)))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL (128) (.var 9))))))) (.branch 15 (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 4)) (.var 5)))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 12))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 5))) (.var 11)) (.var 13))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 5))) (.neg (.var 11))) (.neg (.var 13)))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 11))) (.mulL (-4) (.var 12))) (.neg (.var 13)))))) (.branch 19 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 3))) (.mulL (4) (.var 5))) (.mulL (5) (.var 7))) (.mulL (4) (.var 11))) (.mulL (-5) (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-464) (.var 1))) (.mulL (-2125) (.var 2))) (.mulL (-2584) (.var 3))) (.mulL (2125) (.var 5))) (.mulL (-2992) (.var 7))) (.mulL (-459) (.var 8))) (.mulL (-2125) (.var 11))) (.mulL (2992) (.var 12))) (.mulL (-459) (.var 13))))))) (.branch 22 (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 90) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 91)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 10)))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.num 42) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 43)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 10)))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 166) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 167)) (.var 13)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 1)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 1))))))) (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 90) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 91)) (.var 8)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num 128) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 129)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 20 (.step 21 (.sum 17 10 0x5051002a180e060182032080e0c086000070081820) (.step 22 (.step 23 (.sum 17 12 0x4070e012005c280a080c8c07300001820140686040300c502c) (.sum 26 14 0x63e00b00e581800020985d802003a0050e5802e109a049188004e0960005d80101760088c7c00d1dc002878981c)) (.step 23 (.step 24 (.step 25 (.step 26 (.sum 26 13 0x5f181c039606000082614300804268121430040e5802a17600085d801e03a0052b6580014300c80cc034) (.sum 27 13 0x193c034130f0383c90080a60409050c00e1e48020ddee00048400304880142e38004000a0982ce40cd9c802e)) (.sum 17 7 0x2038400810288017060c820321830)) (.sum 27 13 0x50c00e6ef70003c90040001413193c0082e3806167200b82ce40c890800609100285302048792010098781c)) (.step 24 (.step 27 (.step 28 (.step 29 (.step 30 (.sum 16 9 0x818100c103c802e0821083a0838202c1008) (.step 31 (.sum 19 3 0x1000f8041e0081b) (.sum 20 9 0x8280080e008100101a8003e0082002004018300103a))) (.step 30 (.sum 16 10 0x8162021200c2038403cf8302008403a0836402c) (.step 31 (.sum 19 3 0x1000f8041e0081b) (.sum 20 8 0x20048003e008100082001828008300101a00822)))) (.step 29 (.step 30 (.sum 18 9 0x1808040b2802e080f028300209028180a0e8080c) (.step 31 (.sum 19 3 0x1000f8041e0081b) (.sum 20 9 0x8200101a018300200400838008280080e8003e0103a))) (.step 31 (.sum 35 12 0x84d00020176000780426800d80109a02401a21807509a0000f8021340090014740080030ad02c000020098173fdc180009d6836) (.sum 20 8 0x101a0083002004008220082000838018288003e)))) (.step 29 (.step 30 (.sum 18 9 0x283a020902830a00b8203c06020080c040b02818) (.step 31 (.sum 19 3 0x1000f8041e0081b) (.sum 20 9 0x1830020040103a8003e0080e0082000810008280101a))) (.step 30 (.sum 26 12 0x4268048ac203a0aea0d80e58165d8007a13402c000809909a03c35a802046a830426800509a00c) (.step 31 (.sum 19 3 0x20f0040dc003e) (.sum 20 8 0x8200081002004018280101a008308003e00822))))) (.step 30 (.sum 24 12 0xa180084268125d8006a1802c0e801442683cbb003042680100082650c00c0e5818e5802e) (.step 31 (.sum 19 3 0x206e001f0083c) (.sum 20 8 0x82002804008068003e0101a008220081001828))))))) (.step 23 (.sum 26 13 0xc7382015c00518e7012000c09898782879200798e700131ce0402ec019bb000b969c8022f4801042680e) (.step 31 (.sum 30 12 0x39600b8000082602ec000804268010109a04800e58180109a06c00e801401430020050c0280176001a134003e) (.sum 29 13 0x13a8003e0b9f0010639c0481b5c04000030260f24004036b80400ae0028027501a01584070639c00403b800c059c822))))
  h (by decide +kernel)
end G75L3z03
namespace G75L4z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 16 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 32)) (.var 2))) (.le (.num 0) (.add (.num 32) (.neg (.var 2)))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 3 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 9))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 4))) (.var 8))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 4))) (.neg (.var 8))))))) (.branch 7 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.var 5) (.var 6))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 5)) (.mulL (2) (.var 6))) (.mulL (-4) (.var 9))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.add (.var 0) (.var 2))))) (.branch 11 (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 2)) (.neg (.var 6))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 2)) (.var 6)) (.neg (.var 8))) (.var 10))) (.alt (.both (.le (.num 0) (.add (.add (.add (.neg (.var 2)) (.var 6)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 2) (.neg (.var 6))) (.var 8)) (.neg (.var 10))))) (.both (.le (.num 0) (.add (.add (.add (.var 2) (.var 6)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 2)) (.neg (.var 6))) (.var 8)) (.neg (.var 10)))))))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (-32) (.var 7))) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.mulL (32) (.var 7))) (.var 8)) (.neg (.var 10)))))))) (.branch 14 (.branch 13 (.leaf (.both (.le (.num 0) (.var 3)) (.le (.num 0) (.neg (.var 3))))) (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 8)) (.neg (.var 10)))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 6) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8))))))))) (.branch 24 (.branch 20 (.branch 18 (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.neg (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.add (.neg (.num 1)) (.var 6)) (.var 10))))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.neg (.var 9)))) (.le (.num 0) (.neg (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 10))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.add (.num 1) (.neg (.var 6))))))))))) (.branch 22 (.branch 21 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-4327335) (.var 0))) (.mulL (8654670) (.var 1))) (.mulL (4327335) (.var 3))) (.mulL (-11231424) (.var 5))) (.mulL (-4327335) (.var 6))) (.mulL (-4327335) (.var 8))) (.mulL (17309340) (.var 9))) (.mulL (766705) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 6)))))))) (.branch 28 (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 4)))) (.le (.num 0) (.var 4))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 7)))) (.le (.num 0) (.var 7)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 31)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 30) (.var 0))))))) (.branch 30 (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 21 (.step 10 (.step 15 (.sum 35 9 0x2103d380c5da6280040000020a1081e9c0a2103d3819840f4e05455438a0382ecbc4086ca96c01e) (.step 17 (.sum 35 9 0x4207a702ad952d804455438a0397698a0012103d381e000001050840f4e0642ecbc4082103d3814) (.step 17 (.sum 36 9 0x4207a701ecc64938024207a70192103d3810840f4e0064207a70141550e2822840f4e02a000001028) (.step 22 (.step 23 (.sum 35 9 0x3c2e2e82e4207a7021081e9c0a9081e9c0ca103d381e1ab635058840f4e050000004141b2a5b022) (.sum 36 9 0x6ca96c0062103d38142103d381905d9788101550e282e000000828b0cd628024207a702a2103d381e)) (.sum 36 9 0x5d9788102103d38194207a702a6ca96c0061550e280e2103d381e2103d38140000008289b7c8002c))))) (.step 10 (.step 14 (.sum 36 10 0x2103d38144207a700e0000008282103d38124207a70004207a702a840f4e0062103d38191b2a5b01c97b807002) (.sum 36 10 0x2103d3819b2e262002840f4e0061b2a5b01c0000008284207a702a2103d38144207a700026dd4c00e2103d3812)) (.step 10 (.sum 36 10 0x1b2a5b00c2103d381926dd4c01a4207a70002103d3814b2e2620020000008282103d3812840f4e0064207a702a) (.step 10 (.step 15 (.sum 36 9 0x2103d38192ed3140020000008284207a702a26dd4c01a1b2a5b00c2103d3814840f4e01e2103d3812) (.step 16 (.sum 36 9 0x8284207a702a2103d381926dd4c01a2103d38141b2a5b01e2103d38122ed314002840f4e020) (.sum 36 9 0x840f4e00600000082826dd4c0202103d38122103d38192103d38144207a701ed9bfae0024207a702a))) (.step 14 (.step 22 (.sum 35 8 0x1ab6350580000020a1081e9c092103d3815785c5d039081e9c0a9081e9c082103d3819) (.sum 36 9 0x2103d38192103d3812840f4e00697b80702c4207a702a4207a700e0000008282103d38151b2a5b01c)) (.step 22 (.step 17 (.sum 36 9 0x82826dd4c00e4207a702a2103d38152ed3140022103d38122103d3819840f4e0221b2a5b01c) (.step 17 (.sum 35 8 0x840f4e054840f4e064000004140d5b1a82c4207a7020840f4e049081e9c0abc2e2e822) (.step 23 (.sum 35 9 0x4207a702a000001050f0b8ba089081e9c0c8d5b1a82c4207a7024840f4e055e17174172103d3810) (.step 24 (.sum 13 6 0x1045030415205500080b) (.sum 36 11 0x2103d382ab0cd628024207a70301550e282e2103d380a2103d381905d9788100000008282103d38122103d38016ca96c006))))) (.sum 36 9 0x26dd4c00e0000008282103d38191b2a5b01c2103d3812840f4e006b2e26202c4207a702a2103d3815))))))) (.step 25 (.sum 13 4 0x819202101680c) (.step 26 (.step 27 (.step 28 (.step 14 (.step 18 (.sum 17 9 0x8040407040e0103808170412020220068080b) (.sum 12 2 0x82482a)) (.sum 17 6 0x200680808081c0207010160817)) (.step 10 (.sum 12 2 0x814836) (.step 10 (.sum 36 11 0x3654b603826dd4c00e0000008282103d38190f776a00126dd4c008840f4e006b2e26200205d9788141b2a5b00a2103d3812) (.step 10 (.sum 37 11 0x1e17174028000003050f0b8ba0383185bd40908c634c0042aa1c50297d31f600226dd4c00409b7530040c616f5032f0b8ba006) (.step 10 (.sum 37 11 0x136ea60004c616f5024f0b8ba038785c5d00309b7530040c616f5032785c5d00a0aa87140a5f4c7d80080000030504dba98008) (.step 29 (.step 18 (.sum 14 9 0x183a204380420a880a200481440e1824) (.sum 12 2 0x82a824)) (.step 18 (.sum 36 12 0x82805d9788171b2a5b00a26dd4c03a2103d3801bb2f100343654b6038840f4e0242103d3812d9bfae0022103d381926dd4c008) (.sum 12 2 0x82a824)))))))) (.step 28 (.step 14 (.sum 41 11 0x2103d380181b37f5c01012f700e03806cdfd700700840f4e06400000010517177b5003401081e9c1b025ee01c02c165c4c40380b8bbda817) (.sum 17 6 0x102f003404040202c10381038)) (.step 18 (.sum 36 10 0x9b7c800022103d38360000008286ca96c0242103d38082103d380a4207a70382103d381905d9788101550e280e) (.sum 12 2 0x82a824)))) (.step 29 (.step 18 (.sum 17 9 0x183a0c120e0101054081004050205a00681032) (.sum 12 2 0x82a824)) (.step 10 (.step 15 (.step 30 (.sum 36 10 0x82855b0600024207a703205d97883c2103d383a2103d38192103d380a2103d38142103d3808840f4e01e) (.step 31 (.sum 39 10 0x1081e9c0a0000000828840f4e007c1081e9c0200d952d81e0840f4e01e04207a70321081e9c0e81081e9c0b855b060002) (.sum 39 11 0x9b75300681081e9c0b02103d381906ca96c0640840f4e052103d3801f0840f4e01e000000105006ca96c02817698a001026dd4c008))) (.step 16 (.sum 35 9 0x8284207a703c840f4e051081e9c0cc207a7008d952d80401765e2042211fb4011550e283a) (.step 18 (.sum 39 10 0x2103d380f0840f4e02404207a7028366feb80081081e9c0c826dd4c0200840f4e01000000020a2103d3801a02103d3816) (.sum 12 2 0x82482a)))) (.step 10 (.sum 17 4 0xc000205810290034) (.step 10 (.sum 36 11 0x8282103d3819840f4e006b2e26200226dd4c01a26dd4c0082103d38122103d38141b2a5b00a4207a70003654b6032) (.step 10 (.step 19 (.sum 13 4 0x415209a06480a) (.step 19 (.step 32 (.sum 13 4 0x413202d011040) (.step 16 (.sum 36 10 0x26dd4c0082ed31400200000082826dd4c01a3654b60402103d3812840f4e0201b2a5b00a2103d38142103d3819) (.sum 36 9 0xd9bfae002840f4e0402103d38144207a700a840f4e0062103d38192103d381200000082826dd4c020))) (.step 19 (.step 15 (.sum 36 9 0x840f4e03200000082826dd4c0262103d3819840f4e01e55b0600022103d38124207a700a2103d3814) (.step 18 (.sum 36 9 0x840f4e0242103d38122103d3819d9bfae0024207a701e00000082826dd4c0262103d38144207a7008) (.sum 12 2 0x82a824))) (.step 19 (.step 32 (.sum 37 10 0x12f700e016840f4e0066cdfd70042cb89880980000010502103d38126cdfd700d0840f4e0525ee01c0802103d3819) (.step 16 (.sum 36 10 0x2ed3140022103d381426dd4c00826dd4c01a840f4e0202103d38193654b60402103d38121b2a5b00a000000828) (.sum 12 2 0x826820))) (.sum 14 9 0x82a40c88142001806e01080a6098810))))) (.sum 17 4 0x801a02000102c0815)))))))))
  h (by decide +kernel)
end G75L4z00
namespace G75L4z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 3))) (.branch 2 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 6))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))))) (.branch 5 (.branch 4 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 2))) (.var 5))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 2))) (.neg (.var 5)))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 6 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 3)) (.mulL (2) (.var 4))) (.mulL (-4) (.var 6))) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.var 1) (.neg (.var 6)))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.both (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.var 7))) (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.neg (.var 7)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-32) (.var 0)) (.var 3)) (.var 5))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (138474720) (.var 0))) (.mulL (-3560630) (.var 1))) (.mulL (-11231424) (.var 3))) (.mulL (-4327335) (.var 4))) (.mulL (-4327335) (.var 5))) (.mulL (17309340) (.var 6))) (.mulL (766705) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))))) (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 2)))) (.le (.num 0) (.var 2))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 10 (.sum 36 8 0x26dd4c00a000001812630b7a8109f39a9014296dc18001550e280e1550e2808f0b8ba00c) (.step 11 (.sum 36 8 0x630b7a810517f1101426dd4c00a296dc1800f0b8ba0160000018121550e28081550e280e) (.step 12 (.sum 13 4 0x403a022030804) (.step 13 (.sum 14 8 0x20288146068806600880ee059018) (.step 14 (.sum 39 9 0x3654b601800000010240d952d80500d952d803005d97880f04dba98034366feb8002103d3800e0840f4e002) (.sum 38 8 0x1e17174042aa1c5001c3c2e2e8008517f11014000000604826dd4c00a055438a03904d599000))))))
  h (by decide +kernel)
end G75L4z02
namespace G75L4z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 32)) (.var 3))) (.le (.num 0) (.add (.num 32) (.neg (.var 3)))))) (.leaf (.le (.num 0) (.var 6)))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 11))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2)))))) (.branch 7 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 5))) (.var 10))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 5))) (.neg (.var 10)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 11))) (.neg (.var 12)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 1) (.var 3))))) (.branch 11 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (-32) (.var 9))) (.neg (.var 10))) (.var 12))) (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.mulL (32) (.var 9))) (.var 10)) (.neg (.var 12)))))) (.leaf (.both (.le (.num 0) (.add (.var 4) (.mulL (-256) (.var 8)))) (.le (.num 0) (.add (.neg (.var 4)) (.mulL (256) (.var 8)))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 3)) (.var 4)))) (.leaf (.le (.num 0) (.add (.var 2) (.neg (.var 11)))))) (.branch 15 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 4))) (.var 10)) (.var 12))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 4))) (.neg (.var 10))) (.neg (.var 12)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 10))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-4327335) (.var 1))) (.mulL (-3560630) (.var 2))) (.mulL (4327335) (.var 4))) (.mulL (-11231424) (.var 6))) (.mulL (-4327335) (.var 7))) (.mulL (-4327335) (.var 10))) (.mulL (17309340) (.var 11))) (.mulL (766705) (.var 12)))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 178) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 179)) (.var 10)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 90) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 91)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 166) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 167)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 9)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 332) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 333)) (.var 12))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.num 89) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 90)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.num 256) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 257)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 165) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 166)) (.var 7))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num 169) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 170)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 334) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 335)) (.var 12)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.num 258) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 259)) (.var 4))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.num 257) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 258)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 17 (.step 18 (.sum 18 10 0xc060080e040543804060182824800898000060701810) (.step 19 (.step 20 (.step 21 (.step 22 (.sum 18 12 0x60702004060a010150c060280a0203850260a0358000800b01810) (.sum 17 7 0x20901028182a8016080103050080e)) (.step 23 (.step 22 (.sum 17 10 0x20302026080502040201a08154000020aa0058081c) (.step 24 (.sum 39 12 0xd1c9e605c1081e9c04000000041002103d381404207a7024156c1800083472798184207a7002c0840f4e038bdd60020004207a700d0630b7a818) (.step 26 (.sum 16 8 0x81010188000080d1034082e080a081c) (.step 27 (.step 28 (.sum 39 13 0x840f4e0061081e9c061081e9c00b01081e9c00826dd4c036000000104009b75300741081e9c090d1c9e60340d1c9e60181baf9ae0e06cdfd700102103d3814) (.sum 13 7 0x204207081c406c09905c80a)) (.sum 40 13 0x99603083004207a70141081e9c00602103d38360630b7a80c04207a700102103d381c840f4e002c1b37f5c0020c616f503404207a7012000000102006ebe6b82e))))) (.step 27 (.step 28 (.sum 17 7 0x40088106c081d081c02054205c082a) (.step 25 (.step 24 (.sum 17 9 0x8101013020a8201a10308011040e010380815) (.sum 39 13 0x1081e9c0320596d8902a0840f4e0701081e9c0804207a7012000000204002ecbc4036cb6c4801104207a70010dd7cd70540aa87140c055b06000101765e2026)) (.sum 18 9 0x80e80088182e040282032060a0100d080981015))) (.step 24 (.sum 39 13 0xbb2f100d000000204005d9788098375f35c1502cb6c4815156c180004375f35c0c0840f4e00d02103d381c04207a706d65b62400882103d380084207a7012) (.step 26 (.sum 17 7 0x20ba0044082a0406820542068080a) (.step 25 (.sum 38 13 0x4ba59880c3185bd40495d62260323185bd4006ecbc4002218c2dea0701765e2015000000c0806ebe6b80e25d2cc40d0630b7a8363ba8eea0c0b5e6fd802) (.sum 18 9 0x80e060b82032060a0202680088101504028100d))))))) (.step 26 (.sum 38 13 0x21349238283185bd400545fc4403418c2dea070a2fe2200d000000c0801765e201518c2dea040eea3ba824bb2f1000886ebe6b80e5758898018c616f5012) (.step 28 (.sum 36 12 0x2103d380e630b7a8082cb6c480c4207a7001cc64938284207a70121550e2810596d890341765e20381550e281c840f4e006000001020) (.step 22 (.sum 18 11 0x181c0a0281806800b0080e0e010303814098181004054280d) (.step 29 (.sum 17 9 0x8140c1d06018101c10341c020203200580808) (.sum 39 13 0x6ebe6b83ab2db1200440b2db120541081e9c0801765e20262103d3800c6cdfd700a005d97880682103d381c0840f4e00200000040801550e280404207a7012)))))) (.step 21 (.sum 35 12 0x840f4e04d550e28069081e9c084207a70014a78e5005081e9c048000008101765e202a596d8901c840f4e071081e9c060214ff808) (.step 22 (.sum 39 12 0x1b2a5b000c0840f4e04025d2cc41500bb2f100e840f4e00581081e9c0041081e9c0e02103d381500000020401081e9c048b0cd6280103654b6008) (.step 27 (.step 30 (.step 31 (.step 24 (.sum 40 13 0x2103d381c02103d38100ab60c0002840f4e002c04207a701206ebe6b83e06ebe6b8300c616f50261081e9c01a04207a701400000010200630b7a80c04207a7001) (.step 32 (.sum 17 9 0x2026801604100106c081d0806020502060083c) (.sum 17 7 0x20702081002c040802050207c083c))) (.step 32 (.sum 13 7 0x20f906c80c4042076081026) (.step 20 (.step 24 (.sum 37 12 0x478ad40a86049e404000000104018127901c18127900d478ad400881e423d08014fa9700e0a7d4b81805b026c0084207a70242103d3801) (.step 25 (.sum 38 13 0x1765e20151baf9ae038630b7a81018c2dea070eea3ba83012e9662030b5e6fd802bb2f100088974b31026000000c0815d62260323185bd4004c616f5012) (.sum 14 5 0x80e60a083e40f2032))) (.sum 39 12 0x20401081e9c04a103d3801102103d38151b2a5b000c1081e9c0041081e9c0804ba59882a06ca96c01002ecbc40381081e9c0e1619ac5028)))) (.sum 39 12 0x4207a702a0d952d8068517f1100304207a701200000020400840f4e07095a3078014207a700220974b310780840f4e0402103d380080bb2f100e)) (.step 31 (.step 24 (.sum 40 13 0x102002103d381c04207a70011081e9c01a840f4e002c04207a70140630b7a80c0ab60c000202103d383606ebe6b83e0c616f502604207a701206ebe6b830) (.step 33 (.sum 39 12 0x4dba9807c2103d3809800000041004207a700c04207a7084366feb80082e990101802103d381204207a70020840f4e052103d380160840f4e006) (.step 34 (.sum 20 3 0x800440084200817) (.sum 43 13 0x4207a701cc616f50008801a393cc0f801081e9c0a00d9bfae00200000001040006ca96c0c003185bd40b00840f4e00600840f4e06c1081e9c00b001081e9c09002103d3801)))) (.sum 40 12 0x202004207a701c04207a701506ca96c01a04504f280204ba59883e04207a70360630b7a80e0840f4e00101765e20060840f4e012840f4e0022))))))) (.step 34 (.sum 43 11 0x1081e9c05c3654b60011004207a701200785c5d03d081e9c001100000000810003654b601400bb4c50004001765e203801b2a5b004004207a7001) (.sum 41 12 0x3185bd40700b2db1207a677c6000880a2fe220080099df180b06166f9000818c2dea0240d952d800603654b600e01b2a5b004018c2dea0020000003020)))
  h (by decide +kernel)
end G75L4z03
namespace G75L4z10
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 32)) (.var 2))) (.le (.num 0) (.add (.num 32) (.neg (.var 2)))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 3 (.leaf (.le (.num 0) (.var 9))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 9))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1)))))) (.branch 7 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 4))) (.var 8))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 4))) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.var 8)))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.add (.var 5) (.var 6)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 5)) (.mulL (2) (.var 6))) (.mulL (-4) (.var 9))) (.neg (.var 10)))))) (.branch 11 (.leaf (.le (.num 0) (.add (.var 0) (.var 2)))) (.leaf (.alt (.le (.num 0) (.var 0)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 2)) (.neg (.var 6))) (.var 8)) (.neg (.var 10)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 2)) (.var 6)) (.neg (.var 8))) (.var 10))) (.alt (.both (.le (.num 0) (.add (.add (.add (.neg (.var 2)) (.var 6)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.var 2) (.neg (.var 6))) (.var 8)) (.neg (.var 10))))) (.both (.le (.num 0) (.add (.add (.add (.var 2) (.var 6)) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 2)) (.neg (.var 6))) (.var 8)) (.neg (.var 10)))))))))))) (.branch 14 (.branch 13 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (-32) (.var 7))) (.neg (.var 8))) (.var 10))) (.le (.num 0) (.add (.add (.add (.neg (.var 6)) (.mulL (32) (.var 7))) (.var 8)) (.neg (.var 10)))))) (.leaf (.both (.le (.num 0) (.var 3)) (.le (.num 0) (.neg (.var 3)))))) (.branch 15 (.leaf (.le (.num 0) (.add (.add (.var 5) (.var 8)) (.neg (.var 10))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.var 6) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8)))))))))) (.branch 26 (.branch 21 (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.neg (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.var 10)) (.le (.num 0) (.add (.add (.neg (.num 1)) (.var 6)) (.var 10))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 5)) (.neg (.var 9)))) (.le (.num 0) (.neg (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 8))) (.alt (.le (.num 0) (.neg (.var 10))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 10))) (.le (.num 0) (.add (.num 1) (.neg (.var 6))))))))))) (.branch 23 (.branch 22 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-8686971) (.var 0))) (.mulL (17373942) (.var 1))) (.mulL (8686971) (.var 3))) (.mulL (-22002864) (.var 5))) (.mulL (-8686971) (.var 6))) (.mulL (-8686971) (.var 8))) (.mulL (34747884) (.var 9))) (.mulL (1539133) (.var 10))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 33) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 34)) (.var 8))))))))) (.branch 30 (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 4)))) (.le (.num 0) (.var 4))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 7)))) (.le (.num 0) (.var 7)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 31)) (.neg (.var 0)))) (.le (.num 0) (.add (.num 30) (.var 0))))))) (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num 15) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 16)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 22 (.step 11 (.step 16 (.sum 36 9 0x4246bd80e00000082a59d97c002848d7b02c2aca808104246bd81b4246bd8160bbe1e812da227c020) (.step 18 (.sum 36 9 0x4246bd8164246bd81b4246bd820848d7b02cda227c02400000082a2aca8081059d97c0020bbe1e812) (.step 18 (.sum 37 9 0x848d7b0204246bd80da1235ec0580000020542aca80824848d7b0161091af604a1235ec00d92036d802) (.step 23 (.step 24 (.sum 36 9 0x36889f0244246bd81278cf5c8304246bd8204246bd81b848d7b02c1ef5e082e00000082a4246bd816) (.sum 37 9 0x4246bd81605df0f40921235ec0b1b444f800c4246bd8200000004150ab2a020c2bd8cf10044246bd81b)) (.sum 37 9 0x133fbf802e05df0f4091091af606c848d7b02c848d7b02c15654040836889f00180000010544246bd820))))) (.step 11 (.step 15 (.sum 37 10 0x1091af60012c6bd30021b444f80f21235ec0b1091af602000000082a21235ec0a1091af606e1235ec00c4246bd816) (.sum 37 10 0x1054848d7b000b17a390011091af606c6d113e03c4e04dc01021235ec0a1091af6059091af6059091af6006)) (.step 11 (.sum 37 10 0x9c09b8039091af600621235ec0a00000020a9091af60004246bd8164246bd8161091af606ec5e8e400436889f00e) (.step 11 (.step 16 (.sum 37 9 0x4246bd81b1b444f8071091af6058b3b2f800400000082a21235ec0a21235ec0b09c09b8039091af6020) (.step 17 (.sum 37 9 0x82a21235ec0d9091af6059091af60584e04dc01c21235ec0a16765f000a1235ec04436889f020) (.sum 37 9 0x848d7b02c4246bd8101091af606c0000010544246bd81427026e0116c3e538008848d7b02d091af6006))) (.step 15 (.step 23 (.sum 36 8 0x4246bd81200000082a4246bd81b848d7b02c1ef5e082e4246bd8174246bd81478cf5c81e) (.sum 37 9 0x36889f01e21235ec0dcb1af4c0b8848d7b02e4246bd8144246bd80821235ec0b21235ec00c00000082a)) (.step 23 (.step 18 (.sum 37 9 0x4e04dc01021235ec0d9091af605c848d7b02836889f01e00000041516765f000a1235ec048848d7b02c) (.step 18 (.sum 36 8 0x78cf5c8244246bd8121ef5e082e4246bd8144246bd81700000082a848d7b02c4246bd81b) (.step 24 (.sum 36 9 0x4246bd81b78cf5c8244246bd81200000082a4246bd8171ef5e082e848d7b02c4246bd81478cf5c830) (.step 25 (.step 26 (.sum 13 6 0x100081741220b101b034) (.sum 13 4 0x40620c9011034)) (.sum 37 10 0x1b444f800c2aca80830af633c4011091af60c9091af60580bbe1e81221235ec009091af60500000010544246bd81b))))) (.sum 37 9 0x4246bd81b1b444f80f58bd1c80b8848d7b028848d7b02c21235ec0b9381370040000001055091af6006))))))) (.step 27 (.sum 13 4 0x407202a06c80d) (.step 28 (.step 29 (.step 30 (.step 15 (.step 19 (.sum 17 9 0x826801c020781014103c04080203410080819) (.sum 12 2 0x82682c)) (.sum 17 6 0x2078080a801c02078101a0819)) (.step 11 (.sum 12 2 0x81683a) (.step 11 (.sum 37 11 0x4246bd80183e18c40024e04dc01021235ec0d93813700286d113e0184246bd81400000041558bd1c8008da227c0780bbe1e816) (.step 11 (.sum 38 11 0x2aca8081678cf5c801af0c9e600231b50e20504674b700113813700489c09b800a31b50e206de33d7203c3c67ae403000000182a) (.step 11 (.sum 38 11 0x4e04dc01227026e00049c09b800abc327980082aca8081631b50e206cf19eb900c00000060a9e33d7203c78cf5c8018c6d438814) (.step 31 (.step 19 (.sum 14 9 0x8122058801e01082c40f183e2031826) (.sum 12 2 0x82682c)) (.step 19 (.sum 37 12 0x1b444f8064246bd809aef87a00704e04dc00a21235ec0093813700f8177c3d0324246bd81b36889f01e6c3e538008848d7b02800000082a) (.sum 12 2 0x82682c)))))))) (.step 30 (.step 15 (.sum 42 11 0x1091af6006b75948400e0258d7a603c01091af606c12c6bd300d000000020a81b0f94e00a058bd1c80781b0f94e01005baca4206404246bd83a) (.sum 17 6 0x1014080d081e400e0103c0819)) (.step 19 (.sum 37 10 0x267f7f00044246bd83a21235ec0d8ab2a02041091af60784246bd80c21235ec0502ef87a048000001054da227c026) (.sum 12 2 0x82682c)))) (.step 31 (.step 19 (.sum 17 9 0x81804090609a0070082c081b0e0101018183e) (.sum 12 2 0x82682c)) (.step 11 (.step 16 (.step 32 (.sum 37 10 0x848d7b07c4246bd81b21235ec061091af6028848d7b02c848d7b036848d7b01029f79600080000010540bbe1e840) (.step 33 (.sum 40 10 0x4246bd81b000000082a0848d7b03e04246bd81904246bd816848d7b0042036889f0400a7de580021091af60200848d7b00a) (.sum 40 11 0x6d113e036848d7b0042000000082a04246bd81b04e04dc01c1091af6020036889f00c04e04dc00a04246bd818059d97c00204246bd816))) (.step 17 (.sum 36 9 0x82a4246bd8204246bd81b0bbe1e81284a3fc802848d7b00ada227c0224246bd8162aca8083e) (.step 19 (.sum 40 10 0x848d7b00a1b0f94e002000000082a0848d7b020848d7b003804246bd81604e04dc02204246bd81b1091af602604246bd818) (.sum 12 2 0x82c826)))) (.step 11 (.sum 17 4 0x801c02060102c1800) (.step 11 (.sum 37 11 0x58bd1c8008000001054848d7b00027026e00e1091af60586d113e0184246bd814848d7b0031091af606c9c09b80146d113e036) (.step 11 (.step 20 (.sum 13 4 0x41640d9018828) (.step 20 (.step 34 (.sum 13 4 0x822202901a828) (.step 17 (.sum 37 10 0x6d113e01800000082a27026e00516765f0008848d7b0284e04dc01c36889f0221091af606c848d7b02d091af6022) (.sum 37 9 0x1091af600621235ec0b6c3e5380089c09b8044848d7b00c848d7b0221091af60500000010544246bd81b))) (.step 20 (.step 16 (.sum 37 9 0x82a21235ec0b13813700a0848d7b0284246bd81b4246bd8064246bd80821235ec06ca7de58002) (.step 19 (.sum 37 9 0x848d7b0204246bd80500000020a89c09b80504246bd81621235ec0dc246bd809b61f29c0044246bd814) (.sum 12 2 0x82c826))) (.step 20 (.step 34 (.sum 38 10 0x58bd1c80a1091af60066c3e5380704246bd8169635e98111b0f94e00a1091af606d2c6bd300d00000020a84246bd814) (.step 17 (.sum 37 10 0x848d7b02c6d113e0441b444f80613813700289c09b8039091af602221235ec0d96765f00080000010544246bd814) (.sum 12 2 0x828822))) (.sum 14 9 0x1828204880c2001806e011036205882c))))) (.sum 17 4 0x40b8206010010038)))))))))
  h (by decide +kernel)
end G75L4z10
namespace G75L4z12
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 7 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 3))) (.branch 2 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 6))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))))) (.branch 5 (.branch 4 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 2))) (.var 5))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 2))) (.neg (.var 5)))))) (.leaf (.le (.num 0) (.var 5)))) (.branch 6 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 3)) (.mulL (2) (.var 4))) (.mulL (-4) (.var 6))) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.var 1) (.neg (.var 6)))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.both (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.var 7))) (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.neg (.var 7)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-32) (.var 0)) (.var 3)) (.var 5))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (277983072) (.var 0))) (.mulL (-7147838) (.var 1))) (.mulL (-22002864) (.var 3))) (.mulL (-8686971) (.var 4))) (.mulL (-8686971) (.var 5))) (.mulL (34747884) (.var 6))) (.mulL (1539133) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))))) (.branch 13 (.branch 12 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 2)))) (.le (.num 0) (.var 2))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 10 (.sum 37 8 0x636a1c408138137002800000302446b83b8001565404074fe8e54050559501011e33d7200c) (.step 11 (.sum 37 8 0x235c1dc0028e6774053c67ae402cc6d43881015654040413813700280000030242aca8080e) (.step 12 (.sum 13 4 0x80c201100e808) (.step 13 (.sum 14 8 0x202b816203980240608146068806) (.step 14 (.sum 40 9 0x1091af6002848d7b001c04e04dc01a036889f006000000081206d113e01806d113e01400bbe1e80f1b0f94e000) (.sum 39 8 0x3fe565a0003c67ae40401565404071e33d7200214733ba028000000604827026e005559501001c))))))
  h (by decide +kernel)
end G75L4z12
namespace G75L4z13
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 32)) (.var 3))) (.le (.num 0) (.add (.num 32) (.neg (.var 3)))))) (.leaf (.le (.num 0) (.var 6)))) (.branch 3 (.leaf (.le (.num 0) (.var 11))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 11))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 2))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2)))))) (.branch 7 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 5))) (.var 10))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 5))) (.neg (.var 10)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 11))) (.neg (.var 12)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.var 1) (.var 3))))) (.branch 11 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (-32) (.var 9))) (.neg (.var 10))) (.var 12))) (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.mulL (32) (.var 9))) (.var 10)) (.neg (.var 12)))))) (.leaf (.both (.le (.num 0) (.add (.var 4) (.mulL (-256) (.var 8)))) (.le (.num 0) (.add (.neg (.var 4)) (.mulL (256) (.var 8)))))))) (.branch 14 (.branch 13 (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 3)) (.var 4)))) (.leaf (.le (.num 0) (.add (.var 2) (.neg (.var 11)))))) (.branch 15 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 4))) (.var 10)) (.var 12))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 4))) (.neg (.var 10))) (.neg (.var 12)))))) (.branch 16 (.leaf (.le (.num 0) (.add (.add (.add (.var 6) (.mulL (2) (.var 10))) (.mulL (-4) (.var 11))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-8686971) (.var 1))) (.mulL (-7147838) (.var 2))) (.mulL (8686971) (.var 4))) (.mulL (-22002864) (.var 6))) (.mulL (-8686971) (.var 7))) (.mulL (-8686971) (.var 10))) (.mulL (34747884) (.var 11))) (.mulL (1539133) (.var 12)))))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 9))))) (.leaf (.alt (.le (.num 0) (.add (.num 178) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 179)) (.var 10)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 166) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 167)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 332) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 333)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 90) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 91)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 9)))))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.num 89) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 90)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 257) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 258)) (.var 4)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.num 256) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 257)) (.var 4))))))) (.branch 31 (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 11))) (.le (.num 0) (.add (.neg (.num 1)) (.var 11))))) (.leaf (.alt (.le (.num 0) (.add (.num 334) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 335)) (.var 12)))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.num 258) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 259)) (.var 4))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.num 259) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 260)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 8)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 17 (.step 18 (.sum 18 10 0x607180000c06010150e010180680088282406040080e) (.step 19 (.step 20 (.step 21 (.step 22 (.step 23 (.step 24 (.sum 18 12 0x20381015140b820040c06028280a036003006070182c600001810) (.sum 17 5 0x82a80180209810280824)) (.sum 37 12 0x21235ec071091af6071091af605c848d7b01244743bc011670bea0a21235ec0340000010204246bd8009091af6040848d7b018177c3d02a)) (.sum 38 11 0x848d7b0101670bea0ab9fde5d00021235ec04992036d82c00000040804246bd80e4246bd8018848d7b01c21235ec0606d113e008)) (.step 22 (.sum 14 5 0x80e409882a60b2004) (.step 24 (.sum 41 12 0x848d7b000800000080801091af60200848d7b01c0848d7b009025f6efa0aa1235ec00600c6d43880e06d113e00405505eb20b021235ec00c0848d7b015) (.step 25 (.sum 13 4 0x81920a104880d) (.step 26 (.step 27 (.sum 40 13 0x4246bd8141a524ae03204e04dc01d0de50758341091af60060d2925700c848d7b00301b0f94e02c04246bd81204e04dc03604246bd8011091af60080000000820) (.sum 39 13 0x1df0f7880831b50e2002636a1c404aef87a001112fb77d03257abfdc00c31b50e20d84beddf40602ef87a015000000604031b50e20706f283ac07411a49d82c)) (.sum 40 12 0x97dbbe8340f19eb9010b385f5002214b61b38012b2de2502c1e33d7200614b61b38120d2925700e059c2fa81500000028200f19eb901c110ab1b008)))))) (.step 25 (.step 22 (.sum 16 11 0x810080d10262004080a1032080e10188000182c081c) (.sum 36 11 0x2ef87a026ed9dc282c4246bd810848d7b0010000010204246bd8246d113e02859c2fa80e848d7b012ab2a020064246bd81c)) (.step 22 (.sum 37 11 0x1091af604084607805836889f028e7f7974001381370038848d7b0384246bd8120000004100bbe1e8010848d7b03059c2fa826) (.sum 36 12 0x4246bd81c000001020848d7b0324246bd80c59c2fa80eed9dc282c2ef87a026848d7b0014246bd810ab2a02006848d7b012af57fb828)))) (.step 23 (.step 21 (.step 20 (.sum 37 11 0x4246bd8068848d7b038d2925702800000041013813700a8848d7b0244246bd81853ef2c00173fbcba000848d7b04c4246bd810) (.step 25 (.sum 16 8 0x80d10188000080a081c0810082a1032) (.step 24 (.sum 17 10 0x405c1018400004028102a08100806c00c0104c081c) (.step 27 (.step 28 (.sum 40 13 0x1b0f94e0021a524ae03204246bd81404246bd8010de507583804e04dc03604246bd8120d2925700c1091af60281091af6006848d7b003004e04dc01d0000000820) (.sum 13 7 0x40b90390384052035054810)) (.sum 41 13 0x848d7b014848d7b0018021235ec0040000002040361f29c00204246bd809037941d60a818da87101818da871032099f2bb41401091af60704246bd800c04246bd836))))) (.step 27 (.step 28 (.sum 17 7 0x20da0044102a040e840e0102a0826) (.step 29 (.step 20 (.sum 17 9 0x8150806c0088104c1038040e020402050202e) (.sum 40 13 0x10200de50758260848d7b012055950102804246bd8100177c3d00db385f5002202ef87a02e059c2fa8150848d7b00121235ec03a14fbcb000204246bd81c)) (.sum 18 9 0x101504028080e080b8383a80088100d06018182a))) (.step 20 (.sum 40 13 0x4246bd836b385f500220177c3d00d0de507582604246bd81c000000102021235ec01a0848d7b0121bca0eb02802ef87a02e0848d7b00114fbcb0002059c2fa815) (.step 25 (.sum 17 7 0x40c8101500220413020541054080d) (.step 29 (.sum 39 13 0x2ef87a01557abfdc074636a1c4004636a1c41b1df0f788281bca0eb01c25f6efa030c6d43880912fb77d03218da871038000000c080aa2257c015df0f40022) (.sum 18 9 0x100a060a8080e0601a00220e0e8100d080b81015)))))) (.step 24 (.sum 40 12 0x97dbbe826848d7b00300177c3d00e04246bd81c04246bd8100848d7b01200000010200848d7b0011b444f800604246bd8152bd8cf100206d113e008) (.step 26 (.sum 39 12 0x2b722a0004138137003878cf5c8060c6d438834ab2a02006078cf5c80b8636a1c40902aca8081418da871002000000608027026e003195389601a) (.step 27 (.step 30 (.step 20 (.sum 41 13 0xde507583c0a7de58001037941d60a00848d7b0380c6d43880c04246bd80a0636a1c40b81091af600204246bd810848d7b0018000000040804246bd80340848d7b012) (.step 31 (.sum 40 13 0x4246bd81404e04dc01d04e04dc03600000008201a524ae02e1b0f94e00204246bd8121091af60280de507583e848d7b003004246bd8011091af60060d2925700c) (.sum 40 12 0x4246bd81404246bd8010c6d43883e0848d7b0100d2925703c00000008201b0f94e0020848d7b01c04246bd8121091af6006036889f028848d7b0030))) (.step 31 (.sum 13 7 0x20f101880841b40f903b02e) (.step 20 (.sum 40 12 0xd2925700e00000028200d292570280f19eb901014b61b3801b385f50022059c2fa815097dbbe83e0cfa0b30021e33d7201a0f19eb901c14b61b3812) (.step 22 (.step 29 (.sum 39 13 0x97dbbe80c31b50e200255112be0080000018100c6d43881c05df0f402a636a1c40486f283ac0712fb77d02ebbe1e8004477c3de20a15eaff701d0c6d438810) (.step 32 (.sum 18 9 0x182c02038204004054101d80088203a040d8283c) (.step 33 (.sum 20 3 0x8400081780042) (.sum 44 13 0xd2925700e00f19eb901c01e33d7200602b2de250020059c2fa8150b385f5002200f19eb9010014b61b38120097dbbe81697dbbe80042014b61b38010110ab1b02800000002820)))) (.sum 40 12 0x848d7b00100000010201b444f800604246bd81504246bd81c848d7b00222bd8cf102c097dbbe82606d113e0280848d7b0120177c3d00e04246bd810))))) (.step 30 (.step 20 (.sum 40 12 0x4246bd80104246bd8140000000820848d7b00300848d7b0360c6d4388340d292570280a7de580020848d7b01c1091af601a0d2925703c04246bd812) (.step 33 (.sum 20 3 0x8170083480042) (.sum 44 13 0x1091af60060848d7b003000d2925703c00000000820004246bd80100848d7b01c01b0f94e0020036889f028c6d4388004200848d7b03600c6d438816004246bd812004246bd814))) (.sum 41 12 0x3cfa98401000000080801091af602a0c6d43880e04246bd80e036889f006805df0f400c1091af60010848d7b009025f6efa0f21235ec00440848d7b036)))))))) (.step 33 (.sum 44 11 0x848d7b001000bbe1e80e848d7b000420da227c0022006d113e00800000001020006d113e01400848d7b0170078cf5c81e00b3b2f800200848d7b012) (.sum 42 12 0x51ccee80202f53b64002009a721c05a69c870004201670bea0780da227c010031b50e20381b444f80060636a1c400400000030200636a1c40480da227c01c)))
  h (by decide +kernel)
end G75L4z13
namespace G75L5z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 64)) (.var 3))) (.le (.num 0) (.add (.num 64) (.neg (.var 3)))))) (.branch 2 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 10))))) (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 10))))) (.branch 5 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 5))) (.var 9))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 5))) (.neg (.var 9))))))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.var 9))) (.branch 8 (.leaf (.le (.num 0) (.add (.var 6) (.var 7)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 6)) (.mulL (2) (.var 7))) (.mulL (-4) (.var 10))) (.neg (.var 11))))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.var 1) (.var 3)))) (.leaf (.alt (.le (.num 0) (.var 1)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 3)) (.neg (.var 7))) (.var 9)) (.neg (.var 11)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 3)) (.var 7)) (.neg (.var 9))) (.var 11))) (.alt (.both (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.var 7)) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 3) (.neg (.var 7))) (.var 9)) (.neg (.var 11))))) (.both (.le (.num 0) (.add (.add (.add (.var 3) (.var 7)) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.add (.neg (.var 3)) (.neg (.var 7))) (.var 9)) (.neg (.var 11))))))))))) (.branch 12 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 0)) (.mulL (31) (.var 6))) (.mulL (-8) (.var 7))) (.mulL (4) (.var 11))))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (-64) (.var 8))) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.add (.neg (.var 7)) (.mulL (64) (.var 8))) (.var 9)) (.neg (.var 11)))))) (.branch 15 (.leaf (.both (.le (.num 0) (.var 4)) (.le (.num 0) (.neg (.var 4))))) (.leaf (.le (.num 0) (.add (.add (.var 6) (.var 9)) (.neg (.var 11))))))) (.branch 18 (.branch 17 (.leaf (.alt (.le (.num 0) (.var 11)) (.le (.num 0) (.add (.var 7) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.alt (.le (.num 0) (.var 11)) (.le (.num 0) (.add (.add (.neg (.num 1)) (.var 7)) (.var 11))))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.neg (.var 6)) (.neg (.var 10)))) (.le (.num 0) (.neg (.var 2))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-48986) (.var 0))) (.mulL (-434130) (.var 1))) (.mulL (434130) (.var 2))) (.mulL (434130) (.var 4))) (.mulL (-434130) (.var 6))) (.mulL (-94395) (.var 7))) (.mulL (-434130) (.var 9))) (.mulL (434130) (.var 10))) (.mulL (-94395) (.var 11)))))))) (.branch 23 (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10))))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.num 31) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 32)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 5)))) (.le (.num 0) (.var 5)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 20 (.step 10 (.step 16 (.step 21 (.sum 31 10 0x34fe900a318af820d3fa4019a7f480745fad00b1df2e02ad3fa405069fd200800008131a7f4810) (.step 22 (.sum 30 10 0x20985fad016d3fa40334fe9002d3fa40b34fe9028d3fa4074b85d82ad3fa4050b85d820) (.step 23 (.sum 37 11 0x1a7f480a008108d020069fd201d060c69c10002fd6805b4fe90005c05790180600000081301a7f4806c0d3fa40280efa4982c) (.sum 34 11 0xcc22600605fad00404084680c3db4340b034fe9028017eb406034fe901400000209834fe901d02e17606ae176002e)))) (.step 22 (.sum 30 9 0x34fe900cd3fa40a34fe9014d3fa40745fad016d3fa40b0b85d820d3fa40080000826) (.step 17 (.sum 12 2 0x82c822) (.step 17 (.step 23 (.sum 37 11 0x1a7f4806c0d3fa4029a7f48002e005fad00b00000040981831a7044069fd2028034fe900e815e4060181df493058040846810) (.sum 36 11 0x8260cc226006034fe902809723d02c047c1c01e034fe9014005fad018ed716002e02899280c034fe901d03b5c581a)) (.step 23 (.sum 36 10 0xd3fa4002e000000826034fe9006034fe901b040846822034fe9014034fe9028034fe901d005fad016069fd2002) (.sum 36 11 0x5fad018047c1c01e02899280c000000826034fe901409723d02c034fe901ded716002e0cc22600603b5c581a034fe9028)))))) (.step 10 (.step 16 (.sum 31 11 0x10211a081a7f481434fe900652f1700417eb405b4fe900034fe901469fd202400002099a7f480ec084680e) (.sum 32 11 0x2899282034fe901405fad01834fe902834fe9012cc22600647c1c00e69fd200034fe901d000008269723d004)) (.step 10 (.sum 32 11 0x34fe901d34fe90287d1678003b5c581405fad018000008262899280c47c1c01ecc22600634fe90129723d004) (.step 10 (.sum 32 11 0x2899280c3b5c581434fe901d0000082605fad018065dc80034fe9012cc22600634fe902847c1c01e9723d004) (.step 16 (.step 22 (.step 24 (.sum 31 10 0x41334fe9015170bb06017eb4059a7f480ec084680e69fd20510211a081a7f481634fe9012) (.step 25 (.sum 13 9 0x800402201a064815414202d01c820) (.sum 31 11 0xd3fa4049a7f480e80000826d3fa40642e176039a7f48050b85d8200bf5a02cd3fa40b1a7f4800a978b830))) (.sum 32 10 0x69fd20124084681069fd202869fd20150000102669fd201d57901806c18d3820efa4982c0bf5a016)) (.step 21 (.sum 32 10 0x69fd2012000010261a7f48024f7dd82a0bf5a01669fd202869fd201569fd201d9b8818201a7f4810) (.step 17 (.sum 31 9 0x34fe90128108d040d3fa40882fd680b0000082669fd203ad3fa4055a7f481434fe9002) (.step 17 (.sum 31 10 0x1a7f48144084682ad3fa4004d3fa4019a7f48094084682269fd203ad3fa40542fd680b00000826) (.sum 31 9 0x34fe901d69fd205017eb4059a7f4803000008268108d045a7f48009a7f480ab4fe9012))))))))) (.step 26 (.sum 13 4 0x404202e06880c) (.step 10 (.step 16 (.step 21 (.sum 32 10 0x69fd201d69fd200a69fd20140bf5a016d3fa4034318af8201df2e02a000010261a7f48101a7f4802) (.step 18 (.sum 31 10 0x34fe90010b85d82069fd203a2e1760a9a7f480505fad01669fd2028d3fa4090000041369fd2034) (.sum 12 2 0x828824))) (.step 18 (.sum 31 9 0x34fe902469fd203a2e1760802fd680b69fd2034d3fa4004d3fa4050000041334fe900a) (.sum 12 2 0x824828))) (.step 10 (.step 16 (.sum 31 11 0x1a7f48001a7f480a0000082669fd203b0211a082042340734fe901269fd201017eb4059a7f48032978b802) (.sum 32 11 0x9723d00434fe901469fd200005fad01834fe901d47c1c00ecc226006000008262899282034fe901234fe9008)) (.step 10 (.sum 32 12 0x34fe901d7d167800cc2260069723d00400000826513250342899280a3b5c581434fe901247c1c01e05fad0180c656808) (.step 10 (.step 18 (.sum 32 12 0x47c1c01e5132503405fad01800000826cc2260240c656808065dc80034fe901234fe901d9723d0042899280a3b5c5814) (.sum 12 2 0x824828)) (.step 25 (.step 16 (.step 18 (.sum 13 9 0x804404203902b032400209104080b) (.sum 12 2 0x824828)) (.sum 13 6 0x10168004042055041032)) (.step 18 (.sum 32 11 0xb85d81434fe902434fe901234fe901d4084680a4084680169fd200205fad016000008260b85d8288108d032) (.sum 12 2 0x828824)))))))))
  h (by decide +kernel)
end G75L5z00
namespace G75L5z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 4))) (.branch 2 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 4))) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 2))))))) (.branch 4 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 2)) (.mulL (-2) (.var 3))) (.var 6))) (.le (.num 0) (.add (.add (.var 2) (.mulL (2) (.var 3))) (.neg (.var 6)))))) (.branch 5 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 0)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.var 2) (.neg (.var 7))))) (.branch 8 (.leaf (.both (.le (.num 0) (.add (.add (.var 5) (.neg (.var 6))) (.var 8))) (.le (.num 0) (.add (.add (.neg (.var 5)) (.var 6)) (.neg (.var 8)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-64) (.var 1)) (.var 4)) (.var 6)))))) (.branch 11 (.branch 10 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-48986) (.var 0))) (.mulL (27784320) (.var 1))) (.mulL (94395) (.var 2))) (.mulL (-434130) (.var 4))) (.mulL (-94395) (.var 5))) (.mulL (-434130) (.var 6))) (.mulL (434130) (.var 7))) (.mulL (-94395) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))))) (.branch 12 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 3)))) (.le (.num 0) (.var 3)))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 10 (.sum 31 7 0x17eb4029a7f48060b85d80e000010242e176021a7f480840846814) (.step 11 (.sum 13 4 0x404405900e804) (.step 12 (.sum 36 9 0x40846806000000812069fd2000034fe900200b85d80e005fad00a034fe901408108d016d3fa40018) (.sum 34 8 0xb85d800600b85d80e02e17601005fad00a0a5e2e00034fe900210211a04000000812))))
  h (by decide +kernel)
end G75L5z02
namespace G75L5z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 15 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 64)) (.var 4))) (.le (.num 0) (.add (.num 64) (.neg (.var 4)))))) (.branch 2 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 12))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 12))))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 6))) (.var 11))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 6))) (.neg (.var 11))))))))) (.branch 11 (.branch 9 (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 12))) (.neg (.var 13))))) (.leaf (.le (.num 0) (.var 0)))) (.branch 10 (.leaf (.le (.num 0) (.add (.var 2) (.var 4)))) (.leaf (.le (.num 0) (.var 1))))) (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 34) (.var 1)) (.mulL (31) (.var 7))) (.mulL (-8) (.var 8))) (.mulL (4) (.var 13))))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (-64) (.var 10))) (.neg (.var 11))) (.var 13))) (.le (.num 0) (.add (.add (.add (.neg (.var 8)) (.mulL (64) (.var 10))) (.var 11)) (.neg (.var 13))))))) (.branch 14 (.leaf (.both (.le (.num 0) (.add (.var 5) (.mulL (-512) (.var 9)))) (.le (.num 0) (.add (.neg (.var 5)) (.mulL (512) (.var 9)))))) (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 4)) (.var 5)))))))) (.branch 22 (.branch 18 (.branch 16 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 0)) (.mulL (-2) (.var 5))) (.var 11)) (.var 13))) (.le (.num 0) (.add (.add (.add (.var 0) (.mulL (2) (.var 5))) (.neg (.var 11))) (.neg (.var 13)))))) (.branch 17 (.leaf (.le (.num 0) (.add (.add (.add (.var 7) (.mulL (2) (.var 11))) (.mulL (-4) (.var 12))) (.neg (.var 13))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-48986) (.var 1))) (.mulL (-434130) (.var 2))) (.mulL (94395) (.var 3))) (.mulL (434130) (.var 5))) (.mulL (-434130) (.var 7))) (.mulL (-94395) (.var 8))) (.mulL (-434130) (.var 11))) (.mulL (434130) (.var 12))) (.mulL (-94395) (.var 13))))))) (.branch 20 (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.num 179) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 180)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 332) (.neg (.var 8)))) (.le (.num 0) (.add (.neg (.num 333)) (.var 8)))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3)))))))) (.branch 26 (.branch 24 (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 178) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 179)) (.var 6)))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 666) (.neg (.var 13)))) (.le (.num 0) (.add (.neg (.num 667)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))))) (.branch 28 (.branch 27 (.leaf (.alt (.le (.num 0) (.add (.num 512) (.neg (.var 5)))) (.le (.num 0) (.add (.neg (.num 513)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 10)))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.neg (.var 12))) (.le (.num 0) (.add (.neg (.num 1)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 18 (.step 19 (.step 20 (.sum 16 11 0x200480001828080a080d101c1024081e10260810080e) (.step 21 (.step 22 (.sum 19 12 0x300c0406600160301c0501a60000040705024050540e0100c080181e) (.step 23 (.sum 16 11 0x82a1806102e081038041026081e080d8000080e101c) (.step 24 (.sum 34 14 0x981480301a7f480802e1760601a7f481e00000208ae176002c1302900b834fe90061a7f480a01a7f48300d3fa400434fe9012069fd204005fad014) (.step 25 (.step 26 (.sum 13 7 0x40b9061034404203106481f) (.sum 14 10 0x6018810e01081e203480e20a90264091034)) (.sum 30 13 0x34fe901269fd20c8812402849b420986e730043be5c021a7f481e17eb40534fe902e3be5c03b4fe900169fd20300000822))))) (.step 23 (.step 27 (.sum 19 12 0x501a0601a001b0181e030200406404070280a30000140b81c020301c) (.sum 18 10 0x1c01200360c01808180a098081e04038101c020408000)) (.sum 30 13 0x5fad0140000208926d0826204900a1a7f4810d3fa40486e73004d3fa4004ef9702ad3fa40b9a7f481e3be5c039a7f480c)))) (.step 22 (.sum 18 10 0x4070100a020980810800b0800008090081902078100d) (.step 27 (.step 21 (.sum 18 10 0x4034101c20000081e02098102a080900810800d80819) (.step 23 (.sum 18 10 0x2078202e040288000020400819040720036040340826) (.step 28 (.step 26 (.sum 34 12 0xd3fa4008000008220d3fa40040b85d8182042340b834fe90380d3fa40d2e176002c10211a03034fe9012017eb405034fe902a) (.sum 18 9 0x100d800d8082604028081e020641034080900810)) (.sum 19 12 0x5014060181c1c0280d300000607a001b0301c0302002038080c85024)))) (.step 29 (.sum 43 13 0x69fd200003a0209e7df00801e1951e018000f944c0a0030634e0200069fd2003600d3fa4004801a7f480008004084681615e4060006c002e17600280000004011002bc80c018) (.sum 22 10 0x60280180d00c0900081000207800820004068028048000e800806))))) (.step 22 (.sum 33 14 0x28b5e018062458191a7f48008d3fa404834fe903c05fad01408d5180302354602011aa301c1a7f4810000004116245800b05852f00428b5e024) (.step 26 (.sum 34 12 0x208834fe901210211a03034fe90340d3fa40200b85d81820423409005fad014b85d800b034fe90060d3fa400469fd2002) (.step 29 (.sum 21 3 0x4000e8010680081b) (.sum 37 13 0xac3001a00b85d80501a7f4800402f9d104002354600401d30080800000040880170bb01c02f9d100201d30080f01a7f4804ab0c00007400bf5a014)))))
  h (by decide +kernel)
end G75L5z03
namespace G75L7z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 12 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 3))) (.branch 2 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 6))))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))) (.branch 5 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 2))) (.var 5))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 2))) (.neg (.var 5)))))) (.leaf (.le (.num 0) (.var 5)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.var 3) (.var 4)))) (.branch 8 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 3)) (.mulL (2) (.var 4))) (.mulL (-4) (.var 6))) (.neg (.var 7))))) (.leaf (.le (.num 0) (.add (.var 1) (.neg (.var 6))))))) (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.var 7))) (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.neg (.var 7)))))) (.branch 11 (.leaf (.le (.num 0) (.add (.add (.mulL (-16) (.var 0)) (.var 3)) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5))))))))) (.branch 18 (.branch 15 (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (512) (.var 0))) (.mulL (64) (.var 1))) (.mulL (-37) (.var 3))) (.mulL (-32) (.var 4))) (.mulL (-32) (.var 5))) (.mulL (128) (.var 6))) (.mulL (5) (.var 7))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 2)))) (.le (.num 0) (.var 2)))) (.leaf (.alt (.le (.num 0) (.add (.var 4) (.neg (.var 5)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 4))) (.var 5)))))))) (.branch 21 (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 4)) (.mulL (2) (.var 4))) (.neg (.var 5))) (.mulL (2) (.var 7)))) (.le (.num 0) (.add (.add (.add (.num 3) (.mulL (-2) (.var 4))) (.var 5)) (.mulL (-2) (.var 7)))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 2)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 4)))) (.le (.num 0) (.var 4)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 13 (.step 14 (.sum 19 7 0x2c030800a5601a2003802060140736010) (.step 15 (.sum 21 8 0x1b00e002060200142001a1b002400078160180280e) (.sum 20 8 0x3b01c0b0123b0146001a76004b001e018181280e))) (.step 16 (.sum 13 4 0x405202500d020) (.step 17 (.step 15 (.step 11 (.sum 21 8 0x94110800208002c02813200104000780103012800) (.step 18 (.sum 13 4 0x40b4091012806) (.sum 21 8 0x941110009001030200088000f00a04c8000852800))) (.sum 21 8 0x1000a04a08a0003c02813200020800186500000818)) (.step 14 (.step 18 (.sum 14 8 0x800881220390096071006608a024) (.step 15 (.step 19 (.sum 22 8 0x4a0380b012c0007801818094018760261d80903b008) (.step 20 (.sum 22 8 0x1d80001280ec00078600061d80103b0281ac04c01818) (.sum 14 6 0x203a026a049028608981c))) (.step 19 (.sum 20 8 0x60006b001e3b01c0b0121280e01818760263b014) (.step 21 (.sum 16 7 0x801e201c182a081220260814080e) (.step 22 (.sum 16 6 0x81c102c08090806801e0814) (.step 23 (.sum 21 9 0x1280629400100010360590002e06c0400a04c010301282a) (.sum 20 8 0x18181280e600060b0123b014b002e3b00076004))))))) (.step 15 (.step 24 (.sum 14 8 0x60c18042020812203881a4083802) (.sum 21 9 0x10001e0d81004a0c0050260081806c0414a0702500c40004)) (.sum 20 8 0xb001e760043b014600060b0121280e3b01c01818))))))
  h (by decide +kernel)
end G75L7z02
namespace G75L7z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 21 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 9)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 5))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 2) (.neg (.var 5))) (.mulL (-2) (.var 10)))) (.le (.num 0) (.add (.add (.neg (.var 2)) (.var 5)) (.mulL (2) (.var 10))))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 1)) (.neg (.var 3))) (.mulL (9) (.var 6))) (.mulL (-12) (.var 9))))) (.leaf (.le (.num 0) (.var 4)))) (.branch 8 (.leaf (.le (.num 0) (.var 0))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 1) (.neg (.var 2))) (.var 3)) (.mulL (-16) (.var 8)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 2)) (.neg (.var 3))) (.mulL (16) (.var 8)))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 1) (.neg (.var 2))) (.mulL (-3) (.var 7)))) (.le (.num 0) (.add (.add (.neg (.var 1)) (.var 2)) (.mulL (3) (.var 7)))))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.var 5) (.neg (.var 9))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 2) (.var 3)) (.mulL (-3) (.var 4)))) (.le (.num 0) (.add (.add (.neg (.var 2)) (.neg (.var 3))) (.mulL (3) (.var 4))))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 2)) (.neg (.var 3))) (.mulL (3) (.var 6))) (.mulL (-12) (.var 9))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 6) (.mulL (4) (.var 2))) (.mulL (-5) (.var 3))) (.mulL (-6) (.var 5))) (.mulL (15) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.neg (.num 3)) (.mulL (-12) (.var 0))) (.mulL (-32) (.var 1))) (.mulL (-32) (.var 2))) (.mulL (5) (.var 3))) (.mulL (192) (.var 5))) (.mulL (-111) (.var 6))) (.mulL (384) (.var 9)))))))) (.branch 18 (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 10)))) (.le (.num 0) (.var 10)))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 7)))) (.le (.num 0) (.var 7)))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 8)))) (.le (.num 0) (.var 8))))))))) (.branch 32 (.branch 26 (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 1)))) (.le (.num 0) (.add (.num 2) (.var 1)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 7)))) (.le (.num 0) (.add (.num 3) (.var 7))))) (.branch 25 (.leaf (.alt (.le (.num 0) (.add (.num 3) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 4)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 5)) (.neg (.var 1)))) (.le (.num 0) (.add (.num 4) (.var 1)))))))) (.branch 29 (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 8)))) (.le (.num 0) (.add (.num 2) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 1)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 1))))))) (.branch 30 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 10))))) (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 8)))) (.le (.num 0) (.add (.num 1) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 16)) (.neg (.var 3)))) (.le (.num 0) (.add (.num 15) (.var 3))))))))) (.branch 37 (.branch 34 (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 7)))) (.le (.num 0) (.add (.num 2) (.var 7))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))) (.branch 35 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8))))) (.branch 36 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 7)))))))) (.branch 40 (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 1)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 1))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 10))))))) (.branch 41 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 4))))) (.branch 42 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 1)) (.var 10)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 15 (.step 16 (.sum 20 9 0x9016960201b00c1b01e0800a03818360140081c0600e) (.step 17 (.sum 15 8 0x10318008c03180c303c2058c04b022) (.step 18 (.step 19 (.step 20 (.step 21 (.sum 17 8 0x808980081014481e24060a0a8302d0028) (.step 22 (.step 23 (.step 24 (.sum 15 10 0xc063030605c404cc03080a102d800a40f1809) (.step 25 (.sum 19 9 0x600e6001980018040e10016de03c540c8f0011280a) (.step 26 (.sum 20 10 0x600e02817100321280807824c00344d80625030378000081c) (.step 27 (.sum 21 10 0x25022c000606c0b0a2033de00180004194190300380203928036) (.sum 16 8 0xc034100a180c08108036282c0816901e))))) (.sum 13 4 0x40920b105582e)) (.step 26 (.sum 20 9 0xc0034378000d82a0600e0081c280281282c6000602811) (.step 24 (.sum 17 10 0x20050481e301a0a0241014480c08088a018302c5030) (.step 28 (.step 29 (.sum 15 9 0x8161013207b01a180c100c40e081d080a) (.step 30 (.step 31 (.step 27 (.sum 21 10 0x25006cc000606c0b0a20306505812811f78000300380203980004) (.sum 21 10 0x4002c600060800818003001038c00047bc000180386507d00036)) (.sum 17 8 0x4050c0902022481e801e0405c507c6034)) (.sum 16 9 0x1838080a08080820803c481e103a08106034))) (.step 32 (.step 30 (.sum 21 10 0x1b02d800049401e0ca0e3de0000101c144063000181801c12811) (.sum 16 9 0x8200808803c103008131840081718240810)) (.step 29 (.sum 16 9 0x80608110816103a0812180c080980281840) (.step 30 (.sum 22 11 0x2001608a0440081c25e1006000c3de0022803c180018328123000100600e) (.sum 21 11 0x4a05cca0740600e19404002072000782d806600020400406f048f7800))))))))) (.sum 17 9 0x1810240f0405f0050080a30010a04cf04c3024)) (.step 20 (.sum 22 11 0x600060800580081c30001022811180030978260ca0480600e3de00228028) (.step 33 (.sum 16 9 0x81708201022080818421824081008138028) (.step 34 (.step 26 (.sum 22 11 0x97842080058228110020706000c018038600060ca04a280443000d037800) (.step 35 (.sum 15 8 0x301260318230818303d80d0c030816) (.step 36 (.sum 16 9 0x184808138028182408080817082008101046) (.sum 22 11 0x32812180030f780008a0446000625e1200600e300012280440800580081c)))) (.sum 21 11 0x3de0018000900044080080020705b00c0600e194040de0902502e65022))))) (.step 20 (.step 23 (.step 30 (.sum 21 10 0x2c4009e00065880000a070650143b0160a808ac4092a00781e00e) (.sum 20 9 0x5882e5881e0d8101d813d803c1000a0600e0081c60006)) (.step 29 (.sum 16 9 0x812103a08060816182e0809802808111824) (.step 26 (.sum 20 11 0x81c4003a0600e37800200081281240006280283782ec003402811) (.step 37 (.step 30 (.sum 16 7 0x803c182408161012084a302e0811) (.sum 16 9 0x103a080a803c184a081008080820481e6034)) (.step 38 (.step 32 (.sum 13 6 0x3080809425204e098806) (.sum 16 9 0x1824081108120809802808061840104c0816)) (.sum 20 11 0x4004cc0004200080081cf7800128123782e2802802811400060600e)))))) (.step 26 (.step 37 (.step 19 (.step 28 (.sum 16 8 0x802808100813481e080a103818266002) (.sum 20 9 0xa20340081c100130280a210001b0380600e6000630026)) (.step 34 (.sum 16 7 0x8163026804418241012084a0811) (.sum 16 9 0x184a080a804408086002081010220820481e))) (.step 33 (.step 34 (.sum 20 10 0x600062004a0600e0d813378002804428842c00340081c02811) (.sum 22 10 0x960110158130960400081c1020780600e3000d00801a0c001840842)) (.sum 22 10 0x2580901200e0c80580181c0c0048db006018078900429000d00b81a))) (.step 39 (.step 33 (.sum 16 10 0x8028481e60340810204e1006100948421813080a) (.step 34 (.sum 16 9 0x8060811104e081680441842081208091824) (.sum 21 9 0x1e034030070140242503010010050270020720008865006))) (.step 40 (.step 33 (.sum 16 9 0x81308178028104e08201850080818420810) (.step 34 (.step 41 (.sum 21 11 0x4a05def00100028080080ca0205b00c6504e1bc29002071800080600e) (.sum 22 11 0x328128a01100081c30001020016180018228111801480600e25e108f7800)) (.sum 21 11 0x400406f0a032808600023de0002502e0600e328270b601a000880081c))) (.step 24 (.step 34 (.sum 17 10 0x1014603480220a018302c503024281207850121011) (.sum 21 9 0x650060f01a400110250300a0300040e0180380a01210010)) (.step 19 (.step 29 (.sum 16 10 0x8028481e4826603408101009203a18131006080a) (.sum 21 10 0x760107603a0900758801016020b002809405006071ca00d62000)) (.step 34 (.sum 20 11 0x600e0081c378264000602811200084003028044f780012812c0004) (.sum 21 10 0x2c40083b0087280304a029600881200e00c0e02c040ec06162000))))))))))) (.step 20 (.step 23 (.step 30 (.sum 21 10 0x7602c3280ab10020540456203cb100c0140e5400f03c01de0006) (.step 18 (.sum 17 9 0xa8021409920130078782e04050c09030201017) (.step 21 (.sum 17 8 0x141504045500418168014120909008080a) (.step 41 (.sum 21 10 0x20020f781e194150020700c01c378520940bc000f0c000cc0004) (.sum 21 10 0x3c000c3b016a80142c4078650140281c0a808d880103c01cb1052))))) (.sum 22 11 0x6000c080058c0004002070228110ca0486000625e0b80600e3de07a28028)) (.step 16 (.sum 21 7 0x6c00a0020381b0100600707606005014c0020) (.step 17 (.step 33 (.step 34 (.step 19 (.sum 16 10 0x4804100648260810a802080a2022802818131009) (.sum 16 9 0x1022080980441826180c0816080608120811)) (.sum 16 10 0x10091006484280442022a802080a480418130810)) (.step 34 (.sum 16 9 0x102208160809180c08121842080608118044) (.sum 21 9 0x100100940c0180381404465006028048780080103900044))) (.step 18 (.sum 21 11 0x1940880c01c128171bc12300011ef03c2d8060040e4000a06501010010) (.step 19 (.step 41 (.sum 16 9 0x81380281852102218260810080808200817) (.step 34 (.step 22 (.sum 16 9 0x80284804080aa802182c0820080808101022) (.step 42 (.sum 16 8 0x2054185210090811082c081680441006) (.step 40 (.sum 21 11 0x1941502002012817194043de0785b00c0081c1bc28300012000500600e) (.step 35 (.sum 16 8 0x811804410090816082c185010062046) (.sum 21 10 0x1600501200e058083940180303962004094055880787601076046))))) (.sum 22 10 0x200680081c960110c0004096040158131020987f81e01803830006))) (.step 28 (.step 34 (.sum 16 7 0x811804430261824081608381012) (.sum 16 9 0x8044081048041838080a082010220808a802)) (.step 41 (.sum 20 10 0x81cf781e25022128084d8060600e028171003807852c0004) (.sum 23 9 0x481c025035e78078690292f100606c01c1180584801c6c0004)))))))))
  h (by decide +kernel)
end G75L7z03
namespace G75L7z12
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 11 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 3))) (.leaf (.le (.num 0) (.var 6)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 3))) (.neg (.var 6))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 1))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 2))) (.var 5))) (.le (.num 0) (.add (.add (.var 1) (.mulL (2) (.var 2))) (.neg (.var 5))))))))) (.branch 8 (.branch 6 (.leaf (.le (.num 0) (.var 5))) (.branch 7 (.leaf (.le (.num 0) (.add (.var 3) (.var 4)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 3)) (.mulL (2) (.var 4))) (.mulL (-4) (.var 6))) (.neg (.var 7))))))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.var 4) (.neg (.var 5))) (.var 7))) (.le (.num 0) (.add (.add (.neg (.var 4)) (.var 5)) (.neg (.var 7)))))) (.branch 10 (.leaf (.le (.num 0) (.add (.add (.mulL (-16) (.var 0)) (.var 3)) (.var 5)))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 2)) (.var 5))))))))) (.branch 16 (.branch 13 (.branch 12 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (1737216) (.var 0))) (.mulL (217152) (.var 1))) (.mulL (-280000) (.var 3))) (.mulL (-108576) (.var 4))) (.mulL (-108576) (.var 5))) (.mulL (434304) (.var 6))) (.mulL (16965) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 2)))) (.le (.num 0) (.var 2))))) (.branch 14 (.leaf (.alt (.le (.num 0) (.add (.var 4) (.neg (.var 5)))) (.le (.num 0) (.add (.add (.neg (.num 1)) (.neg (.var 4))) (.var 5))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2)))))))) (.branch 19 (.branch 17 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.add (.add (.neg (.num 4)) (.mulL (2) (.var 4))) (.neg (.var 5))) (.mulL (2) (.var 7)))) (.le (.num 0) (.add (.add (.add (.num 3) (.mulL (-2) (.var 4))) (.var 5)) (.mulL (-2) (.var 7)))))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.add (.num 6) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 7)) (.var 4))))) (.branch 21 (.leaf (.alt (.le (.num 0) (.add (.num 7) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 8)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 0)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 0))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 12 (.sum 13 4 0x404c06100c80a) (.step 13 (.step 14 (.step 10 (.sum 32 8 0x1a820008350400180f53281a222e00000212281135040014d410001c00000816) (.step 15 (.sum 13 4 0x404a05100d01e) (.sum 32 8 0x8160f53281ad410001c350400043504001e021228111a82000857320000))) (.sum 32 8 0xd410001c000008160f53281a1a8200123cb0000002122811350400041a820006)) (.step 16 (.step 15 (.sum 14 8 0x80790068009009204181a2039820) (.step 14 (.step 17 (.sum 32 9 0x104a900803099010d410001c0a37700612dad800051bb80e00000816209520222095201e) (.step 18 (.sum 32 8 0x20952004104a9024d410001c051bb80e000008161d8b9011336ff8001a820006) (.sum 14 6 0x808a810608181a409080e))) (.step 17 (.sum 30 8 0x205830990100a412001a820006146ee03904a9012c26400720952022) (.step 19 (.sum 16 7 0x801c081020202022080e08121826) (.step 20 (.sum 16 6 0x1028081208060809801c0820) (.step 21 (.sum 32 9 0x3504000457320000021228110f5328260f532806165db028d410002a000008160b2ed808) (.sum 30 8 0x205b099002a146ee03830990108254801104a90128c95a001a820006))))))) (.step 14 (.sum 32 9 0x2122811d410001c165db01847ded8200f53280c0b2ed8080f5328063504000400000816) (.sum 30 8 0x146ee03800008160c2640420952004c264007232568206a08001904a9012)))))
  h (by decide +kernel)
end G75L7z12
namespace G75L7z13
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 20 (.branch 10 (.branch 5 (.branch 2 (.branch 1 (.leaf (.le (.num 0) (.var 6))) (.leaf (.le (.num 0) (.var 9)))) (.branch 3 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 6))) (.neg (.var 9))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 5))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 2) (.neg (.var 5))) (.mulL (-2) (.var 10)))) (.le (.num 0) (.add (.add (.neg (.var 2)) (.var 5)) (.mulL (2) (.var 10))))))))) (.branch 7 (.branch 6 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 1)) (.neg (.var 3))) (.mulL (9) (.var 6))) (.mulL (-12) (.var 9))))) (.leaf (.le (.num 0) (.var 4)))) (.branch 8 (.leaf (.le (.num 0) (.var 0))) (.branch 9 (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 1) (.neg (.var 2))) (.var 3)) (.mulL (-16) (.var 8)))) (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.var 2)) (.neg (.var 3))) (.mulL (16) (.var 8)))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 1) (.neg (.var 2))) (.mulL (-3) (.var 7)))) (.le (.num 0) (.add (.add (.neg (.var 1)) (.var 2)) (.mulL (3) (.var 7)))))))))) (.branch 15 (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.var 5) (.neg (.var 9))))) (.leaf (.both (.le (.num 0) (.add (.add (.var 2) (.var 3)) (.mulL (-3) (.var 4)))) (.le (.num 0) (.add (.add (.neg (.var 2)) (.neg (.var 3))) (.mulL (3) (.var 4))))))) (.branch 13 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (2) (.var 2)) (.neg (.var 3))) (.mulL (3) (.var 6))) (.mulL (-12) (.var 9))))) (.branch 14 (.leaf (.le (.num 0) (.add (.add (.add (.add (.num 6) (.mulL (4) (.var 2))) (.mulL (-5) (.var 3))) (.mulL (-6) (.var 5))) (.mulL (15) (.var 6))))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.neg (.num 3)) (.mulL (-40716) (.var 0))) (.mulL (-108576) (.var 1))) (.mulL (-108576) (.var 2))) (.mulL (16965) (.var 3))) (.mulL (651456) (.var 5))) (.mulL (-840000) (.var 6))) (.mulL (1302912) (.var 9)))))))) (.branch 17 (.branch 16 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 10)))) (.le (.num 0) (.var 10))))) (.branch 18 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 8)))) (.le (.num 0) (.var 8)))) (.branch 19 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 7)))) (.le (.num 0) (.var 7)))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8)))))))))) (.branch 30 (.branch 25 (.branch 22 (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 7)))) (.le (.num 0) (.add (.num 3) (.var 7)))))) (.branch 23 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 4)) (.neg (.var 1)))) (.le (.num 0) (.add (.num 3) (.var 1))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 2)) (.neg (.var 8)))) (.le (.num 0) (.add (.num 1) (.var 8))))) (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.le (.num 0) (.add (.neg (.num 1)) (.var 9)))))))) (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 8)))) (.le (.num 0) (.add (.num 2) (.var 8))))) (.branch 29 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 16)) (.neg (.var 3)))) (.le (.num 0) (.add (.num 15) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 1)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 1))))))))) (.branch 35 (.branch 32 (.branch 31 (.leaf (.alt (.le (.num 0) (.add (.num 8) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 9)) (.var 2))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 3)) (.neg (.var 7)))) (.le (.num 0) (.add (.num 2) (.var 7)))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.branch 34 (.leaf (.alt (.le (.num 0) (.add (.num 4) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 5)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 1)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 1)))))))) (.branch 37 (.branch 36 (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 10)))))) (.branch 38 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 7))))) (.branch 39 (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 10))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 4)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 15 (.sum 31 9 0x2cbb6014000010380b98e0611196c007c41601e0ee9202c5976c03027c300706a0800a) (.step 16 (.step 17 (.sum 17 10 0xa040080a5401400889008280914030605890181011) (.step 18 (.sum 16 10 0x80a4804a8024824100980221006081018132020) (.step 19 (.sum 16 9 0x180c08160809102080261824081108120806) (.sum 32 11 0x12dad8168c3ad8060d410010fb1c00023cb4d80904f8600e3890880c222e00187969b0200000081cd4100026)))) (.step 18 (.step 17 (.step 20 (.step 21 (.step 22 (.step 23 (.sum 32 10 0x2122811186fd82c09f0c00e1a82000a9f0c00062122802e186fd816494f880c0000101c217e0028) (.sum 16 8 0x4828080a6002802e0810182a102c0813)) (.step 23 (.step 24 (.sum 33 10 0x1ea65005c09f0c00e9f0c0018334500000000020380b2ed81614ea941627c300018431910180f532811) (.step 25 (.step 26 (.step 27 (.sum 16 6 0x82c180c0816081180361032) (.step 28 (.sum 33 10 0x53aa5071059600004f8600023504000d83504002c4f86000c06a0800800000207009f0c01c4f860006) (.sum 17 8 0x8088c0d0202e48280405180c2005c2838))) (.sum 17 8 0x801704044905028320c0b180c09068080a)) (.step 26 (.step 27 (.sum 34 10 0xa754a0b00f53281127c300018218c880c00000407009f0c00e3d4ca00d93e18000482cb000000b2ed816) (.sum 33 10 0x20b2c0000d410003607a9940b8000020705bf2f06804f8600e4f86000213e18001853aa50640d410010)) (.sum 31 9 0x48e5816f4d7000022caa0c8350400504f8600e1b5610693e180010000040e4f860006)))) (.sum 32 9 0xb2ed802e0b2ed8100000081c04f8600e186fd81310bf0028494f882a0d41000a4f860006))) (.step 24 (.sum 33 11 0x27c3000c0fafef05404f8600e27c300060a754a048000010381a8200163345000007250a0449f0c000dc9428022) (.step 29 (.step 30 (.sum 17 8 0x2406120a20044283c30180404410141816) (.step 31 (.step 23 (.sum 16 7 0x811302a180c083a802e10120816) (.sum 16 8 0x813080a0810103a6030183e4828802e)) (.sum 13 4 0x41e60f902483a))) (.step 32 (.step 23 (.sum 33 11 0xa754a0489f0c00189f0c00040d41000b1f5fde0a8392850230596000027c30003013e1803800001039c942802e) (.step 31 (.sum 16 7 0x8170810083a18401013303e802e) (.step 33 (.sum 16 8 0x816083a0811180c1009100680222042) (.step 26 (.sum 33 11 0x3d4ca05c53aa501053aa50426a0800170000020701a8200202df978344f860002096c3601809f0c01d05960000) (.sum 33 11 0x1f5fde0f809f0c01c29d528120000040e27c3000109f0c00681c94281182cb00007250a00883504002c4f860006))))) (.sum 33 11 0x13e1800183504002c29d528120000040e1f5fde0a93e18000905960000e4a1401113e1801003928502204f8600e))))) (.sum 33 10 0x31b3c000c30dfb016929f100200000a07022caa0231655002214ea94056b5c6e0a1253e201818d9e00e)) (.step 32 (.sum 16 9 0x808081318240817081e1020802218400810) (.step 20 (.step 34 (.sum 16 8 0x1824482808108022600210440813080a) (.step 24 (.sum 32 9 0x27c300240212280a0000081c4f8600060d41001353e6980004f8600e86322030165db044) (.step 33 (.sum 16 10 0x4824181348280810603080222042080a10091006) (.sum 32 10 0x9a4fe800051bb80a0309901004f8600e104a90083f3b70060000081c3099002261bf600420952042)))) (.sum 31 9 0x6bec68280000103926e6401a7c300021c2a20400d41001413e180384b1b00b00f7681a)))) (.step 26 (.step 17 (.sum 33 11 0x7250a0443504002c04f8600e27c30006416580003928500449f0c000427c30003000002070fafef04829d52812) (.step 35 (.sum 16 9 0x808184680221020081308100817081e1834) (.step 19 (.step 24 (.sum 33 11 0x13e18001839285022668a000014ea94091f5fde11b9285004c4f86000c4f8600180000020703504002c04f8600e) (.step 36 (.sum 15 8 0x102cc123c1818093008603040c1806) (.step 37 (.sum 16 9 0x80818341048081708100813184a8022081e) (.sum 33 11 0x13e18003009f0c01c29d528120d41000b000002070392850229f0c0004e4a1401313e18001a0b2c00007d7f784a)))) (.sum 33 11 0x27c3000101ea6502e2df978346a08001314ea940820b2c00000d41001012d86c0300000207053aa501004f8600e)))) (.step 34 (.step 20 (.sum 16 8 0x2816081a783478284812301e4844d824) (.sum 32 10 0x4f8600e2cbb60200000081cda18b8280212280a8632200439285006165db008091cb0121b561024)) (.step 20 (.step 35 (.step 19 (.step 24 (.sum 33 11 0x19a2800003504002c04f8600e0e4a140893e1800189f0c00689f0c0030e4a140130a754a048000010387d7f7824) (.step 38 (.step 17 (.sum 16 9 0x8111834080908161824104c080608128022) (.sum 16 10 0x1813100680221009204c080a0810603048464828)) (.step 39 (.step 17 (.sum 33 11 0x20709f0c0069c942802214ea940907250a0460b2c00007d7f78240d41000b27c30001009f0c01c4f860006) (.sum 16 9 0x81e0813184e08100808104c184680220817)) (.sum 33 11 0x7250a0460b2c00007d7f78244f8600027250a00983504002c4f86004e14ea94090000020709f0c000c04f8600e)))) (.sum 33 10 0x3e20b0209f0c000451174000013e180384f86000df105802608e7ac098d5b821180000103806a0801a)) (.step 19 (.step 38 (.sum 16 9 0x8110809184680260806104c183408160812) (.step 32 (.step 17 (.sum 33 11 0x1f5fde1189f0c000c9f0c000482cb000013e1800d009f0c01c1a820016e4a140110a754a048392850220000081c) (.sum 33 11 0xa754a0220b2c00000000081c16fcbc20013e18038a754a0980d41001012d86c033504000893e1800080f532817)) (.sum 33 11 0xa754a0483504002dc942802627c3002007250a0460b2c00000000081c3ebfbc2327c30001009f0c01c4f860006))) (.sum 32 9 0x4f8600060000081c04245044091cb01004f8600e91cb002618d9e0040b2ed8185dd75800))) (.sum 32 9 0xd4100081a82002086322004091cb0440000081c42450006da18b82804f8600e0212280a)))))))
  h (by decide +kernel)
end G75L7z13
namespace G75L8z00
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 14 (.branch 7 (.branch 3 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 4))) (.le (.num 0) (.add (.num 2) (.neg (.var 4)))))) (.branch 2 (.leaf (.le (.num 0) (.var 7))) (.leaf (.le (.num 0) (.var 10))))) (.branch 5 (.branch 4 (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 7))) (.neg (.var 10))))) (.leaf (.le (.num 0) (.var 3)))) (.branch 6 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 6))) (.var 9))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 6))) (.neg (.var 9))))))))) (.branch 10 (.branch 8 (.leaf (.le (.num 0) (.var 9))) (.branch 9 (.leaf (.le (.num 0) (.add (.var 7) (.var 8)))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 7)) (.mulL (2) (.var 8))) (.mulL (-4) (.var 10))) (.neg (.var 11))))))) (.branch 12 (.branch 11 (.leaf (.le (.num 0) (.add (.var 2) (.var 4)))) (.leaf (.alt (.le (.num 0) (.var 2)) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 4)) (.neg (.var 8))) (.var 9)) (.neg (.var 11)))) (.alt (.le (.num 0) (.add (.add (.add (.mulL (-3) (.var 4)) (.var 8)) (.neg (.var 9))) (.var 11))) (.alt (.both (.le (.num 0) (.add (.add (.add (.neg (.var 4)) (.var 8)) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.add (.var 4) (.neg (.var 8))) (.var 9)) (.neg (.var 11))))) (.both (.le (.num 0) (.add (.add (.add (.var 4) (.var 8)) (.neg (.var 9))) (.var 11))) (.le (.num 0) (.add (.add (.add (.neg (.var 4)) (.neg (.var 8))) (.var 9)) (.neg (.var 11))))))))))) (.branch 13 (.leaf (.le (.num 0) (.var 1))) (.leaf (.both (.le (.num 0) (.var 5)) (.le (.num 0) (.neg (.var 5))))))))) (.branch 21 (.branch 17 (.branch 15 (.leaf (.le (.num 0) (.add (.add (.var 7) (.var 9)) (.neg (.var 11))))) (.branch 16 (.leaf (.alt (.le (.num 0) (.var 11)) (.le (.num 0) (.add (.var 8) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.le (.num 0) (.add (.neg (.num 2)) (.var 9))))))) (.branch 19 (.branch 18 (.leaf (.alt (.le (.num 0) (.neg (.var 10))) (.alt (.le (.num 0) (.var 11)) (.le (.num 0) (.add (.add (.neg (.num 1)) (.var 8)) (.var 11)))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.var 7)) (.neg (.var 10)))) (.le (.num 0) (.neg (.var 3)))))) (.branch 20 (.leaf (.alt (.le (.num 0) (.neg (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 9))) (.alt (.le (.num 0) (.neg (.var 11))) (.alt (.le (.num 0) (.add (.neg (.num 2)) (.var 11))) (.le (.num 0) (.add (.num 1) (.neg (.var 8))))))))) (.leaf (.le (.num 0) (.var 0)))))) (.branch 24 (.branch 22 (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 9))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 11)))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 11))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 7))) (.alt (.le (.num 0) (.add (.neg (.num 1)) (.var 10))) (.alt (.le (.num 0) (.add (.neg (.num 3)) (.var 8))) (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 8)))) (.le (.num 0) (.add (.add (.neg (.num 6)) (.mulL (64) (.var 0))) (.var 1))))))))))) (.branch 23 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-437233) (.var 0))) (.mulL (-72875) (.var 1))) (.mulL (-642854) (.var 2))) (.mulL (318178) (.var 3))) (.mulL (642854) (.var 5))) (.mulL (-1000003) (.var 7))) (.mulL (-424246) (.var 8))) (.mulL (-642863) (.var 9))) (.mulL (999997) (.var 10))) (.mulL (12989) (.var 11))))) (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))))) (.branch 26 (.branch 25 (.leaf (.alt (.le (.num 0) (.neg (.var 0))) (.le (.num 0) (.add (.neg (.num 1)) (.var 0))))) (.leaf (.alt (.le (.num 0) (.neg (.var 7))) (.le (.num 0) (.add (.neg (.num 1)) (.var 7)))))) (.branch 27 (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 6)))) (.le (.num 0) (.var 6)))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 23 (.step 11 (.step 16 (.sum 31 11 0x112ca000984ef0084e79301b9cf2f01c0657a048472ac0c73ba4820000010589b5c40ba73c980b355f8828) (.sum 32 11 0x309de01073ba48064e79301626d7102e4e79301b355f882808e558184e797820b86cc8020000082c0195e812)) (.step 11 (.step 15 (.sum 32 12 0x8e558180000082c4ce3901e355f88289cf3380071e0d802824328104e7930144e7978164e79301b26d7102e7a11e806) (.sum 32 12 0x9cf3380032e7c8065eae181e4e797816355f88284e7930144e79301b11ca8812779a48020000082c26d7102e08e55818)) (.step 11 (.sum 32 12 0x33c9b016355f88284e79301bbec4680226d7102e355f981c4e7930140000082c4ce3900e7a11e80608e558184ce3e000) (.step 11 (.step 19 (.step 21 (.sum 12 2 0x82682a) (.step 21 (.step 16 (.sum 32 12 0x355f982a355f882826d7102e7a1218027a11e82008e5581833c9b0164e79301b8243280e4e7930141aaf80010000082c) (.sum 12 2 0x826820)) (.step 21 (.sum 32 12 0xbec4682a355f882826d7102e4e79301b33c9b01608e558180000082c7a11e8061aaf8001f424001c4e79301471e0d826) (.step 21 (.sum 32 12 0x33c9b0164e793014bec4682a4ce3900e355f981c08e5581826d7102e7a11e8061aaf80014e79301b355f88280000082c) (.step 21 (.step 16 (.sum 12 2 0x82a820) (.sum 12 2 0x820826)) (.step 21 (.step 16 (.sum 31 12 0x99c7201c9b5c40ba8078c00ce793014f423d040d57e20a00caf40b88e55818f4243004000020b1aafcc154e79301b) (.sum 12 2 0x820826)) (.step 21 (.sum 32 12 0x4e79301b26d7102e4ce3900ef28e1816bec4682a7a11e8064e793014f424001c0000082c355f882808e55818a414e800) (.step 24 (.step 16 (.sum 34 12 0x112ca00084e79301b80fd9e0c04ce3900e06abe00047a11e8200cf26c0584e7930140d57e607008e5582a0000020b026d7102e) (.sum 12 2 0x826820)) (.step 16 (.sum 31 12 0x6abf106112ca0009aafcc0e33c9b016f423d041338e403a73c980d9aaf8001000010582395606273c980a26d7102e) (.sum 12 2 0x820826)))))))))) (.step 19 (.sum 31 12 0x9cf2602840d28058472ac0c779a48026abf1050000020b136b88174e79301b7c8920037ab860988e5440932e7c806) (.step 19 (.step 21 (.step 16 (.sum 32 12 0x26d7102e08e55818355f98261aaf80017a121802355f88280000082c7a11e8204e79301b33c9b0164e7930148243282a) (.sum 31 12 0x2069402c9b5c40b9f22480091ca88129cf26036d57e20a2f570c10779a48029cf26028000020b1973e40308e55818)) (.step 21 (.step 16 (.sum 32 12 0x8e558188243280e7a11e8204e79301433c9b016355f882826d7102e0000082c355f982a1aaf80014e79301b7a121802) (.sum 32 12 0x355f982a8243282008e55818355f88280000082c1aaf80014e79301433c9b0164e79301bf42400027a11e80626d7102e)) (.step 21 (.sum 12 2 0x82682a) (.step 21 (.sum 32 12 0xf424002a355f88287a11e80626d7102e33c9b0161aaf80010000082c8243280e355f98264e7930144e79301b08e55818) (.step 21 (.step 16 (.sum 12 2 0x82a820) (.sum 32 12 0x355f98264e7930147a11e8060000082c26d7102e8243282033c9b016355f88281aaf8001f424000208e558184e79301b)) (.step 21 (.step 16 (.sum 31 12 0x11cab0300657a05fd090c01500f18019cf260369b5c40bbd08f4104ce3900e00001058d57e20a1aafcc154e793014) (.sum 32 12 0x82c26d7102ef424000208e558180195e826355f88284e79301b4e7978204e79300133c9b02a7a11e8064e793014)) (.step 21 (.sum 12 5 0x82680081682a80e) (.step 24 (.step 16 (.sum 34 12 0x2090ca038355f98261e848600a03f6783009b5c40b84e79301b06abe00040000082c0cf26c0584e7930141e847a08008e5582a) (.sum 31 12 0x11cab0317ab86081973e40326d7102e0000105840d2805a73c980a355f8828ef34900539e4c06df22480091ca8812)) (.step 16 (.sum 32 12 0x1aaf800133c9b01626d7102e355f88304e79301b7a11e8207a1218020000082c08e558184e7930148243280e355f9826) (.sum 31 12 0x9cf26028472a204af570c103e4490010000105823956061aafc418779a480265cf900d39e4c06d36b88171034a016)))))))))) (.step 19 (.sum 31 12 0x9cf2f038000020b273c980099e4d8121f2ec0088857a019aafc41426d7102e9cf260379b21a09a73c980a08e55818) (.sum 32 12 0x82cf424001c26d7102e4e793014355f8828bec468264ce3900e4e79301bf28e18167a11e80608e55818a414e800))))) (.step 15 (.step 16 (.step 25 (.sum 32 12 0x48004e79301b4ce3901e82432810083110324e79781726d7102e355f88284e7930140000082c08e558187a11e820) (.step 26 (.sum 13 9 0x82e40ba019008810406a00206881e) (.sum 32 13 0x82c4e79300108e558184e7930144e79780c0195e812309de01044b2803227a2680873ba48204e79301b355f88289cf2f034))) (.sum 33 12 0x3d08f409453a3408273c980280000202c4dae2017262dd607a29cf600339e4c01b3d095401355f880a0472ac03024fd1017)) (.step 17 (.sum 31 12 0x9cf26036d57e20a273cbc0bce7930144dae205c2395606225940014ce3901e00009000000020b3d08f411355f9810) (.step 17 (.sum 33 12 0x4d6b140f4e797805e73c98036d57e202811cab00c1e847a04936b8805d12ca0022000010164e7930050f425502000012000) (.sum 31 12 0x4dae205d7ab86088472ac0c32e7c80600001058472a2049aafc4144e79301b0000900139e4c053bcd24014e797817)))))))) (.step 27 (.sum 13 4 0x81b203901480d) (.step 11 (.step 16 (.sum 32 12 0x73ba48209cf2f0364e79780c309de0104e7930164e79301b27a2682e355f88280195e81208e558180000082c44b28002) (.sum 32 11 0x4e793016355f88284e797820309de0100000082c08e558180195e8124e79301b73ba480626d7100ab86cc802)) (.step 11 (.step 15 (.sum 32 12 0x8e558189cf3380071e0d8027a11e8064ce3901e26d7100a824328104e793014355f88284e79301b4e7978160000082c) (.sum 32 12 0x4e79781611ca881226d7100a4e79301408e558189cf33800355f88280000082c5eae181e32e7c806779a48024e79301b)) (.step 11 (.sum 32 13 0x4ce3e0004e79301bbec4680233c9b0167a11e806260c802e08e5581899c720364ce3900c355f88280000082c355f981c4e793014) (.step 11 (.step 19 (.sum 13 4 0x81b20b9018826) (.step 19 (.step 18 (.sum 31 12 0x65cf9048472a204936b880508e558187c892003de69200a73c980a0000082c9cf260377ab8609881a500b355f8828) (.sum 12 2 0x82482e)) (.step 19 (.step 16 (.sum 33 13 0x4e7930140d57c0008d57e6098b6d8305c08e55818273c980d8cf26c05a090ca06c355f88283d090c011e847a081048650180000082c) (.sum 32 12 0x4e79301bf424000226d7100a4e79301408e55818355f9826824328200000082c1aaf800133c9b0167a11e806355f8828)) (.step 19 (.step 18 (.sum 31 12 0x105939e4c06ccf26c09355f88284dae201539e4c05336434134e79781c442bd0482395606273c98008f976004) (.sum 12 2 0x82482e)) (.sum 32 13 0x4e79301b99c72036a414e80008e55818355f88287a11e8064e793014f28e1816260c802e0000082cbec468264ce3900cf424001c))))) (.step 26 (.step 15 (.step 18 (.sum 13 9 0x103440ba07904880d4052001008810) (.sum 12 2 0x82482e)) (.sum 13 6 0x206880d40f200102e80a)) (.sum 32 13 0x4e79301b5eadd00108e5581832e7c806779a4802355f88280000082cbd5c303437d7082e5eae180c1034a0164e79301411ca8812))))))))
  h (by decide +kernel)
end G75L8z00
namespace G75L8z02
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 13 (.branch 6 (.branch 3 (.branch 1 (.leaf (.le (.num 0) (.var 5))) (.branch 2 (.leaf (.le (.num 0) (.var 8))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 5))) (.neg (.var 8))))))) (.branch 4 (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 3))))) (.branch 5 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 3)) (.mulL (-2) (.var 4))) (.var 7))) (.le (.num 0) (.add (.add (.var 3) (.mulL (2) (.var 4))) (.neg (.var 7)))))) (.leaf (.le (.num 0) (.var 7)))))) (.branch 9 (.branch 7 (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 5)) (.mulL (2) (.var 6))) (.mulL (-4) (.var 8))) (.neg (.var 9))))) (.branch 8 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.var 3) (.neg (.var 8))))))) (.branch 11 (.branch 10 (.leaf (.both (.le (.num 0) (.add (.add (.var 6) (.neg (.var 7))) (.var 9))) (.le (.num 0) (.add (.add (.neg (.var 6)) (.var 7)) (.neg (.var 9)))))) (.leaf (.le (.num 0) (.add (.add (.mulL (-2) (.var 2)) (.var 5)) (.var 7))))) (.branch 12 (.leaf (.le (.num 0) (.var 0))) (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-437233) (.var 0))) (.mulL (-72875) (.var 1))) (.mulL (1285708) (.var 2))) (.mulL (318178) (.var 3))) (.mulL (-1000003) (.var 5))) (.mulL (-424246) (.var 6))) (.mulL (-642863) (.var 7))) (.mulL (999997) (.var 8))) (.mulL (12989) (.var 9))))))))) (.branch 20 (.branch 16 (.branch 14 (.leaf (.alt (.le (.num 0) (.neg (.var 5))) (.le (.num 0) (.add (.neg (.num 1)) (.var 5))))) (.branch 15 (.leaf (.alt (.le (.num 0) (.neg (.var 3))) (.le (.num 0) (.add (.neg (.num 1)) (.var 3))))) (.leaf (.alt (.le (.num 0) (.add (.neg (.num 1)) (.neg (.var 4)))) (.le (.num 0) (.var 4)))))) (.branch 18 (.branch 17 (.leaf (.alt (.le (.num 0) (.add (.add (.num 1) (.mulL (-2) (.var 7))) (.mulL (3) (.var 9)))) (.le (.num 0) (.add (.add (.neg (.num 2)) (.mulL (2) (.var 7))) (.mulL (-3) (.var 9)))))) (.leaf (.alt (.le (.num 0) (.neg (.var 6))) (.le (.num 0) (.add (.neg (.num 1)) (.var 6)))))) (.branch 19 (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8))))) (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.num 1)) (.var 6)) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.var 6)) (.var 7)))))))) (.branch 23 (.branch 21 (.leaf (.alt (.le (.num 0) (.neg (.var 2))) (.le (.num 0) (.add (.neg (.num 1)) (.var 2))))) (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 2))))))) (.branch 25 (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 4)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.add (.num 2) (.neg (.var 2)))) (.le (.num 0) (.add (.neg (.num 3)) (.var 2)))))) (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.add (.neg (.num 2)) (.mulL (-2) (.var 7))) (.mulL (3) (.var 9)))) (.le (.num 0) (.add (.add (.num 1) (.mulL (2) (.var 7))) (.mulL (-3) (.var 9)))))) (.leaf (.alt (.le (.num 0) (.add (.add (.num 1) (.var 6)) (.neg (.var 7)))) (.le (.num 0) (.add (.add (.neg (.num 2)) (.neg (.var 6))) (.var 7))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 13 (.step 14 (.sum 31 10 0x40c355f88162395101966fb60704e3580d4e7930142069d0142395603881a500932e7c810) (.step 15 (.sum 13 4 0x404a01901501e) (.step 16 (.step 17 (.sum 14 8 0x204981a800901e202080c2071822) (.step 18 (.sum 31 11 0x2407936b980073ba4824032bd0189b5b2019aafc40b309de022000090100000206273c980a08e5580e) (.sum 14 5 0x80c2082024404d81a))) (.step 18 (.sum 31 11 0xcf26c04a73c980a2069d01e6abf102de847a090b5114031034e8082395104023956038000040c2b98e800) (.step 19 (.step 20 (.sum 32 11 0x9cf260281034a01211ca880c779a4800355f881637d7081c0000081832e7c804bd5c301e08e5580e5eae1808) (.step 21 (.sum 13 6 0x103502a404a01a050814) (.sum 32 11 0xcf2e81c355f8816a5aad0004e79301433c9f8086793f02a355f98267a11e8040000081808e5580e0195e813))) (.step 21 (.sum 14 8 0x203181a80a881240198268091009) (.step 22 (.sum 32 11 0x5eae1808779a48001034a012bd5c302a32e7c80411ca880c355f88160000081808e5580e9cf2602c37d7081c) (.step 23 (.sum 13 6 0x100c80940d40ba058814) (.step 24 (.sum 32 11 0x5eae1808779a4800355f881608e5580e32e7c8049cf2603037d7081cbd5c302e1034a01211ca880c00000818) (.sum 31 10 0x1aafc40b26d7100623951018cb9f2010472ac0718ec300040d3a0600000206081a50095eae1814)))))))))) (.step 20 (.sum 32 10 0x8185eae180a08e5580e26d7100611ca880c779a481a32e7c8049cf260281034a012355f8816) (.step 21 (.step 25 (.step 26 (.sum 14 7 0x183480a1813400900420c9014) (.sum 14 8 0x40198346010812203100980ab802)) (.sum 32 10 0x7a11e8040000081811ca8832355f881608e5580e26d710062069d0285eae18149575e81a33c9b012)) (.sum 31 11 0x40d28048b5114031034e80865cf9008a4846069aafc40b4e7930140000103023956039034e81511ca880c))))
  h (by decide +kernel)
end G75L8z02
namespace G75L8z03
open IntSum75
private def tbl:Lean.RArray Formula:=(.branch 17 (.branch 8 (.branch 4 (.branch 2 (.branch 1 (.leaf (.both (.le (.num 0) (.add (.neg (.num 2)) (.var 5))) (.le (.num 0) (.add (.num 2) (.neg (.var 5)))))) (.leaf (.le (.num 0) (.var 8)))) (.branch 3 (.leaf (.le (.num 0) (.var 13))) (.leaf (.le (.num 0) (.add (.add (.num 1) (.neg (.var 8))) (.neg (.var 13))))))) (.branch 6 (.branch 5 (.leaf (.le (.num 0) (.var 4))) (.leaf (.le (.num 0) (.add (.num 1) (.neg (.var 4)))))) (.branch 7 (.leaf (.both (.le (.num 0) (.add (.add (.neg (.var 4)) (.mulL (-2) (.var 7))) (.var 12))) (.le (.num 0) (.add (.add (.var 4) (.mulL (2) (.var 7))) (.neg (.var 12)))))) (.leaf (.le (.num 0) (.add (.add (.add (.mulL (3) (.var 8)) (.mulL (2) (.var 9))) (.mulL (-4) (.var 13))) (.neg (.var 14)))))))) (.branch 12 (.branch 10 (.branch 9 (.leaf (.le (.num 0) (.var 1))) (.leaf (.le (.num 0) (.add (.var 3) (.var 5))))) (.branch 11 (.leaf (.le (.num 0) (.var 2))) (.leaf (.both (.le (.num 0) (.add (.add (.add (.var 9) (.mulL (-2) (.var 11))) (.neg (.var 12))) (.var 14))) (.le (.num 0) (.add (.add (.add (.neg (.var 9)) (.mulL (2) (.var 11))) (.var 12)) (.neg (.var 14)))))))) (.branch 14 (.branch 13 (.leaf (.both (.le (.num 0) (.add (.var 6) (.mulL (-16) (.var 10)))) (.le (.num 0) (.add (.neg (.var 6)) (.mulL (16) (.var 10)))))) (.leaf (.le (.num 0) (.add (.mulL (-8) (.var 5)) (.var 6))))) (.branch 15 (.leaf (.le (.num 0) (.add (.var 4) (.neg (.var 13))))) (.branch 16 (.leaf (.both (.le (.num 0) (.add (.add (.add (.neg (.var 1)) (.mulL (-2) (.var 6))) (.var 12)) (.var 14))) (.le (.num 0) (.add (.add (.add (.var 1) (.mulL (2) (.var 6))) (.neg (.var 12))) (.neg (.var 14)))))) (.leaf (.le (.num 0) (.add (.add (.add (.var 8) (.mulL (2) (.var 12))) (.mulL (-4) (.var 13))) (.neg (.var 14)))))))))) (.branch 25 (.branch 21 (.branch 19 (.branch 18 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.num 2) (.mulL (-2) (.var 4))) (.mulL (4) (.var 6))) (.mulL (5) (.var 8))) (.mulL (4) (.var 12))) (.mulL (-5) (.var 14))))) (.leaf (.le (.num 0) (.var 0)))) (.branch 20 (.leaf (.le (.num 0) (.add (.add (.add (.add (.add (.add (.add (.add (.add (.add (.neg (.num 1)) (.mulL (-437233) (.var 0))) (.mulL (-72875) (.var 2))) (.mulL (-642854) (.var 3))) (.mulL (318178) (.var 4))) (.mulL (642854) (.var 6))) (.mulL (-1000003) (.var 8))) (.mulL (-424246) (.var 9))) (.mulL (-642863) (.var 12))) (.mulL (999997) (.var 13))) (.mulL (12989) (.var 14))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 9)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 9))))))) (.branch 23 (.branch 22 (.leaf (.alt (.le (.num 0) (.neg (.var 4))) (.le (.num 0) (.add (.neg (.num 1)) (.var 4))))) (.leaf (.alt (.le (.num 0) (.neg (.var 8))) (.le (.num 0) (.add (.neg (.num 1)) (.var 8)))))) (.branch 24 (.leaf (.alt (.le (.num 0) (.add (.num 11) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 12)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 9) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 10)) (.var 11)))))))) (.branch 29 (.branch 27 (.branch 26 (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 12)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 12))))) (.leaf (.alt (.le (.num 0) (.add (.num 19) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 20)) (.var 14)))))) (.branch 28 (.leaf (.alt (.le (.num 0) (.add (.num 5) (.neg (.var 7)))) (.le (.num 0) (.add (.neg (.num 6)) (.var 7))))) (.leaf (.alt (.le (.num 0) (.add (.num 10) (.neg (.var 11)))) (.le (.num 0) (.add (.neg (.num 11)) (.var 11))))))) (.branch 31 (.branch 30 (.leaf (.alt (.le (.num 0) (.neg (.var 13))) (.le (.num 0) (.add (.neg (.num 1)) (.var 13))))) (.leaf (.alt (.le (.num 0) (.neg (.var 1))) (.le (.num 0) (.add (.neg (.num 1)) (.var 1)))))) (.branch 32 (.leaf (.alt (.le (.num 0) (.add (.num 21) (.neg (.var 14)))) (.le (.num 0) (.add (.neg (.num 22)) (.var 14))))) (.branch 33 (.leaf (.alt (.le (.num 0) (.add (.num 16) (.neg (.var 6)))) (.le (.num 0) (.add (.neg (.num 17)) (.var 6))))) (.leaf (.alt (.le (.num 0) (.add (.num 1) (.neg (.var 10)))) (.le (.num 0) (.add (.neg (.num 2)) (.var 10)))))))))))
private theorem cert (c:Int.Internal.Linear.Context) (h:present c tbl):False:=
 sumFalse c tbl
  (.step 20 (.step 23 (.step 24 (.sum 17 10 0x300c301a1417080c0101c10170c0860000303c3804) (.sum 16 10 0x101a081e30062828100e08161030081080007004)) (.sum 31 13 0x273c981e4e79302000002099aafc41208e558144e79c05d39e4c048032b4031ddb50289cf260029b5c40294cec00228d2800e)) (.step 25 (.sum 16 8 0x101a0820081e80002804080608101832) (.step 24 (.step 26 (.sum 34 13 0x22554d0000679360384e793012139e5e07826d7100a000002098127e8806023956050362a8834139e5e0403ee218020d57e20904e79c01a) (.step 27 (.sum 13 7 0x40c102e80a41a20a101b036) (.sum 32 15 0xa01e98241ab00814043b08045c9c300eafb6a0361ddb50170000182657db500c1ca9e00aeb6b90013bb6a030eb6b901275b5c8105861b80275b5c81e))) (.step 27 (.step 28 (.step 22 (.sum 17 12 0x281b06078101c2038180d06040501410171002060b0501b8000) (.sum 32 15 0x4e793012273c981e0000082651a50038032b40364e7930015c9c3028286cb00a355f88247a11e80608e55814f424002c273c98100195a00d28d28017)) (.step 29 (.step 30 (.step 31 (.sum 31 14 0x273c980080000826b60d2065e847a0e939e4c0833c9b016f42430049cf26078472ac0a5c9c303e6abf104939e4c04b3c9b01c26d7100a) (.step 32 (.sum 13 5 0x81f82020c907883e) (.step 33 (.sum 16 3 0x81908408042) (.sum 17 10 0x103c30361402040603014080604080603410410042)))) (.step 22 (.sum 17 9 0x480d141e0c06b0000282c0411240d87014281e) (.step 32 (.sum 31 12 0x104d39e5e0cb9dd241d0195e80e6abf10482395605136b88057550602c9cf2602539e4c10184ef0144e793001) (.sum 14 9 0x82020f180d207a80441030366028806)))) (.sum 16 10 0x81e180a80003036283a082008060810180d101a))) (.step 31 (.step 21 (.sum 32 15 0x355f88245b06900cb60d20367a11e81c7a1218024e793001273c981e273c98105c9c303e000008264e79301233c9b01608e558146793603045e2682a) (.step 30 (.step 32 (.sum 33 15 0x1e847a0186abf303e00000826273c9800a432ec0a97270c080679360300472ac0a139e4c049e8480004355f983c1aafc4125bd1600d96f45801833c9b016) (.step 33 (.sum 16 3 0x804208190840) (.sum 36 15 0xb60d201808243281e0f42400020355f8824033c9b016008e5581404e79301204e793001026d7100a067936030b60d200420000008260b7a2c03e07a11e806082432810))) (.sum 31 14 0x273c98093ee218020000104c019740a9aafc412127e88069cf2600223956050776d41f4e79c0364e7930789cf26078cf26c07273ce00c))) (.step 33 (.sum 35 14 0x13d1340404e79300109cf2f018139e4c0480cf26c0703ee21802139e5e06c139e4c0640c27781f0355f8824011cab028000002098093f44034e7930042) (.sum 33 14 0xfe2eb02012c32018961900211fc5d60789e00500400001826500f4c12136ba20386c551040eb6b90125097440206ac02050e90a6014eb6b9001)))))))
  h (by decide +kernel)
end G75L8z03
def long75_0_0:ueU:=⟨94395,434130,-434130,94395,-434130,434130,434130,434130,339735⟩
theorem kzf {j l:ℕ} (lj:l+3<=j) (hl:l=6):long75_0_0.Good72 48986 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_0_0,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  by_contra! bad
  have aH:(0<=(-64)+((2:ℤ)^l)/\0<=64+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aF:0<=i:=by omega
  have av:0<=v:=by clear * - vn;omega
  have aB:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aG:0<=1+(-e):=by clear * - eu;omega
  have aw:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aD:0<=r:=by clear * - rn;omega
  have aC:0<=i+k:=by clear * - ki;omega
  have aq:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have aA:(0<=((2:ℤ)^l*D)\/(0<=(-3)*((2:ℤ)^l)+(-k)+r+(-w)\/(0<=(-3)*((2:ℤ)^l)+k+(-r)+w\/((0<=(-((2:ℤ)^l))+k+(-r)+w/\0<=((2:ℤ)^l)+(-k)+r+(-w))\/(0<=((2:ℤ)^l)+k+(-r)+w/\0<=(-((2:ℤ)^l))+(-k)+r+(-w)))))):=by clear * - mov;omega
  have aj:0<=cash:=by clear * - pos;omega
  have ak:0<=34+cash+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a9:(0<=g/\0<=(-g)):=by clear * - g0;omega
  have al:0<=i+r+(-w):=by clear * - wi;omega
  have ab:(0<=w\/0<=k+w):=by clear * - zero;omega
  have ap:(0<=(-i)+(-v)\/0<=(-e)):=by clear * - nd ii vn iv;omega
  have ai:0<=(-1)+(-48986)*cash+(-434130)*((2:ℤ)^l*D)+(434130)*e+(434130)*g+(-434130)*i+(-94395)*k+(-434130)*r+(-434130)*v+(-94395)*w:=by clear * - bad g0;omega
  have am:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ao:(0<=31+(-((r-e)/2))\/0<=(-32)+((r-e)/2)):=by omega
  exact G75L0z00.cert (.branch 5 (.branch 2 (.branch 1 (.leaf cash) (.leaf ((2:ℤ)^l*D))) (.branch 3 (.leaf e) (.branch 4 (.leaf ((2:ℤ)^l)) (.leaf g)))) (.branch 8 (.branch 6 (.leaf ((r-e)/2)) (.branch 7 (.leaf i) (.leaf k))) (.branch 9 (.leaf r) (.branch 10 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aH,aF⟩,⟨av,⟨aB,aG⟩⟩⟩,⟨⟨aw,aD⟩,⟨aC,⟨aq,aA⟩⟩⟩⟩,⟨⟨⟨aj,ak⟩,⟨a9,⟨al,ab⟩⟩⟩,⟨⟨ap,ai⟩,⟨am,⟨a8,ao⟩⟩⟩⟩⟩
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·by_contra! bad
  have aH:(0<=(-64)+((2:ℤ)^l)/\0<=64+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aF:0<=i:=by omega
  have av:0<=v:=by clear * - vn;omega
  have aB:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aG:0<=e:=by clear * - en;omega
  have aw:0<=1+(-e):=by clear * - eu;omega
  have aD:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aC:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aq:0<=a:=by clear * - an;omega
  have aA:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have aj:0<=cash:=by clear * - pos;omega
  have ak:0<=34+cash+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a9:(0<=k+(-64)*((k-r+w)/64)+(-r)+w/\0<=(-k)+(64)*((k-r+w)/64)+r+(-w)):=by clear * - td;omega
  have al:(0<=g+(-512)*(g/512)/\0<=(-g)+(512)*(g/512)):=by clear * - gd;omega
  have ab:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have ap:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have ai:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have am:0<=(-1)+(-48986)*cash+(-434130)*((2:ℤ)^l*D)+(94395)*e+(434130)*g+(-434130)*i+(-94395)*k+(-434130)*r+(-434130)*v+(-94395)*w:=by clear * - bad;omega
  have a8:(0<=359+(-r)\/0<=(-360)+r):=by omega
  have ao:(0<=179+(-((r-e)/2))\/0<=(-180)+((r-e)/2)):=by omega
  have aM:(0<=332+(-k)\/0<=(-333)+k):=by omega
  have aP:(0<=(-i)\/0<=(-1)+i):=by omega
  have aO:(0<=665+(-w)\/0<=(-666)+w):=by omega
  have aS:(0<=10+(-((k-r+w)/64))\/0<=(-11)+((k-r+w)/64)):=by omega
  have aI:(0<=331+(-k)\/0<=(-332)+k):=by omega
  have aL:(0<=(-e)\/0<=(-1)+e):=by omega
  have aR:(0<=178+(-((r-e)/2))\/0<=(-179)+((r-e)/2)):=by omega
  have aQ:(0<=9+(-((k-r+w)/64))\/0<=(-10)+((k-r+w)/64)):=by omega
  have aK:(0<=(-a)\/0<=(-1)+a):=by omega
  have aN:(0<=512+(-g)\/0<=(-513)+g):=by omega
  have aJ:(0<=1+(-(g/512))\/0<=(-2)+(g/512)):=by omega
  exact G75L0z03.cert (.branch 7 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf cash) (.leaf ((2:ℤ)^l*D)))) (.branch 5 (.branch 4 (.leaf e) (.leaf ((2:ℤ)^l))) (.branch 6 (.leaf g) (.leaf ((r-e)/2))))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf k) (.leaf (g/512)))) (.branch 12 (.branch 11 (.leaf ((k-r+w)/64)) (.leaf r)) (.branch 13 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aH,⟨aF,av⟩⟩,⟨⟨aB,aG⟩,⟨aw,aD⟩⟩⟩,⟨⟨⟨aC,aq⟩,⟨aA,aj⟩⟩,⟨⟨ak,a9⟩,⟨al,ab⟩⟩⟩⟩,⟨⟨⟨⟨ap,ai⟩,⟨am,a8⟩⟩,⟨⟨ao,aM⟩,⟨aP,aO⟩⟩⟩,⟨⟨⟨aS,aI⟩,⟨aL,aR⟩⟩,⟨⟨aQ,aK⟩,⟨aN,aJ⟩⟩⟩⟩⟩
def long75_1_0:ueU:=⟨5,5,2,-1,-5,12,-20,5,0⟩
theorem kzi {j l:ℕ} (lj:l+3<=j) (hl:l=2):long75_1_0.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_1_0,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aH:0<=i:=by omega
  have aF:0<=1+(-i)+(-v):=by clear * - iv;omega
  have av:0<=1+(-e):=by clear * - eu;omega
  have aB:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aG:0<=r:=by clear * - rn;omega
  have aw:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aD:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aC:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have aq:0<=(-4)*((g-(2:ℤ)^l*D)/4)+i+r:=by clear * - lg gd ds;omega
  have aA:(0<=(-v)\/0<=(-2)+r):=by clear * - vr iv ii vn;omega
  have aj:0<=(-1)+(20)*((g-(2:ℤ)^l*D)/4)+(-2)*e+(-12)*i+(-5)*k+(-5)*r+(20)*v+w:=by clear * - bad gd ds;omega
  have ak:(0<=(-e)\/0<=(-1)+e):=by omega
  have a9:(0<=(-v)\/0<=(-1)+v):=by omega
  have al:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  have ab:(0<=(-((g-(2:ℤ)^l*D)/4))\/0<=(-1)+((g-(2:ℤ)^l*D)/4)):=by clear * - ii gd ds;omega
  have ap:(0<=2+(-k)\/0<=(-3)+k):=by omega
  have ai:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by omega
  have am:(0<=1+(-((g-(2:ℤ)^l*D)/4))\/0<=(-2)+((g-(2:ℤ)^l*D)/4)):=by clear * - ii gd ds;omega
  have a8:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by omega
  have ao:(0<=4+(-w)\/0<=(-5)+w):=by omega
  exact G75L1z02.cert (.branch 4 (.branch 2 (.branch 1 (.leaf ((g-(2:ℤ)^l*D)/4)) (.leaf e)) (.branch 3 (.leaf ((r-e)/2)) (.leaf i))) (.branch 6 (.branch 5 (.leaf k) (.leaf r)) (.branch 7 (.leaf v) (.leaf w)))) ⟨⟨⟨⟨aH,aF⟩,⟨av,⟨aB,aG⟩⟩⟩,⟨⟨aw,aD⟩,⟨aC,⟨aq,aA⟩⟩⟩⟩,⟨⟨⟨aj,ak⟩,⟨a9,⟨al,ab⟩⟩⟩,⟨⟨ap,ai⟩,⟨am,⟨a8,ao⟩⟩⟩⟩⟩
 ·by_contra! bad
  have aH:(0<=(-4)+((2:ℤ)^l)/\0<=4+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aF:0<=i:=by omega
  have av:0<=v:=by clear * - vn;omega
  have aB:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aG:0<=e:=by clear * - en;omega
  have aw:0<=1+(-e):=by clear * - eu;omega
  have aD:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aC:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aq:0<=a:=by clear * - an;omega
  have aA:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have aj:(0<=k+(-4)*((k-r+w)/4)+(-r)+w/\0<=(-k)+(4)*((k-r+w)/4)+r+(-w)):=by clear * - td;omega
  have ak:(0<=g+(-32)*(g/32)/\0<=(-g)+(32)*(g/32)):=by clear * - gd;omega
  have a9:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have al:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have ab:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have ap:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have ai:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - wp;omega
  have am:(0<=(-v)\/(0<=(-1)+a/\0<=1+(-a))):=by clear * - va ii vn iv;omega
  have a8:0<=(-1)+(-5)*((2:ℤ)^l*D)+(-2)*e+(5)*g+(-12)*i+(-5)*k+(-5)*r+(20)*v+w:=by clear * - bad;omega
  have ao:(0<=10+(-((r-e)/2))\/0<=(-11)+((r-e)/2)):=by omega
  have aM:(0<=10+(-((k-r+w)/4))\/0<=(-11)+((k-r+w)/4)):=by omega
  have aP:(0<=23+(-r)\/0<=(-24)+r):=by omega
  have aO:(0<=20+(-k)\/0<=(-21)+k):=by omega
  have aS:(0<=(-i)\/0<=(-1)+i):=by omega
  have aI:(0<=1+(-(g/32))\/0<=(-2)+(g/32)):=by omega
  have aL:(0<=41+(-w)\/0<=(-42)+w):=by omega
  have aR:(0<=9+(-((k-r+w)/4))\/0<=(-10)+((k-r+w)/4)):=by omega
  have aQ:(0<=(-a)\/0<=(-1)+a):=by omega
  have aK:(0<=11+(-((r-e)/2))\/0<=(-12)+((r-e)/2)):=by omega
  have aN:(0<=1+(-a)\/0<=(-2)+a):=by omega
  have aJ:(0<=25+(-r)\/0<=(-26)+r):=by omega
  exact G75L1z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf ((2:ℤ)^l*D)) (.leaf e))) (.branch 4 (.leaf ((2:ℤ)^l)) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf (g/32)))) (.branch 11 (.branch 10 (.leaf ((k-r+w)/4)) (.leaf r)) (.branch 12 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aH,⟨aF,av⟩⟩,⟨⟨aB,aG⟩,⟨aw,aD⟩⟩⟩,⟨⟨⟨aC,aq⟩,⟨aA,aj⟩⟩,⟨⟨ak,a9⟩,⟨al,ab⟩⟩⟩⟩,⟨⟨⟨⟨ap,ai⟩,⟨am,a8⟩⟩,⟨⟨ao,aM⟩,⟨aP,aO⟩⟩⟩,⟨⟨⟨aS,aI⟩,⟨aL,aR⟩⟩,⟨⟨aQ,aK⟩,⟨aN,aJ⟩⟩⟩⟩⟩
def long75_1_1:ueU:=⟨0xc645b64149d,0xc645b64149d,-0xd29c4610f58,-2725033909689,-0xbd365b61be9,35137115693750,-54500678193780,0xc645b64149d,0⟩
theorem kzk {j l:ℕ} (lj:l+3<=j) (hl:l=2):long75_1_1.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_1_1,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  by_contra! bad
  have aN:(0<=(-4)+((2:ℤ)^l)/\0<=4+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aL:0<=i:=by omega
  have aF:0<=v:=by clear * - vn;omega
  have aI:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aM:0<=1+(-e):=by clear * - eu;omega
  have aG:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aK:0<=r:=by clear * - rn;omega
  have aJ:0<=i+k:=by clear * - ki;omega
  have aD:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aH:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have ap:(0<=((2:ℤ)^l*D)\/(0<=(-3)*((2:ℤ)^l)+(-k)+r+(-w)\/(0<=(-3)*((2:ℤ)^l)+k+(-r)+w\/((0<=(-((2:ℤ)^l))+k+(-r)+w/\0<=((2:ℤ)^l)+(-k)+r+(-w))\/(0<=((2:ℤ)^l)+k+(-r)+w/\0<=(-((2:ℤ)^l))+(-k)+r+(-w)))))):=by clear * - mov;omega
  have aq:(0<=k+(-4)*((k-r+w)/4)+(-r)+w/\0<=(-k)+(4)*((k-r+w)/4)+r+(-w)):=by clear * - td;omega
  have aj:(0<=g/\0<=(-g)):=by clear * - g0;omega
  have av:0<=i+r+(-w):=by clear * - wi;omega
  have ak:(0<=w\/0<=k+w):=by clear * - zero;omega
  have aC:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 iv ii vn;omega
  have ao:(0<=(-v)\/0<=(-w)):=by clear * - z3 iv ii vn;omega
  have aw:(0<=(-v)\/(0<=w\/0<=(-1)+k+w)):=by clear * - z3 iv ii vn;omega
  have a9:(0<=(-i)+(-v)\/0<=(-e)):=by clear * - nd ii vn iv;omega
  have aA:(0<=(-r)\/(0<=(-2)+r\/(0<=(-w)\/(0<=(-2)+w\/0<=1+(-k))))):=by clear * - sh;omega
  have ai:0<=(-1)+(-0xc645b64149d)*((2:ℤ)^l*D)+(0xd29c4610f58)*e+(0xbd365b61be9)*g+(-35137115693750)*i+(-0xc645b64149d)*k+(-0xc645b64149d)*r+(54500678193780)*v+(2725033909689)*w:=by clear * - bad g0;omega
  have am:(0<=(-e)\/0<=(-1)+e):=by omega
  have al:(0<=(-i)\/0<=(-1)+i):=by omega
  have aB:(0<=1+(-k)\/0<=(-2)+k):=by omega
  have a8:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by omega
  have ab:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have aQ:(0<=(-1)+(-((k-r+w)/4))\/0<=((k-r+w)/4)):=by omega
  have aP:(0<=(-3)+(-((2:ℤ)^l*D))\/0<=2+((2:ℤ)^l*D)):=by omega
  have aO:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by omega
  exact G75L1z10.cert (.branch 5 (.branch 2 (.branch 1 (.leaf ((2:ℤ)^l*D)) (.leaf e)) (.branch 3 (.leaf ((2:ℤ)^l)) (.branch 4 (.leaf g) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf i) (.branch 7 (.leaf k) (.leaf ((k-r+w)/4)))) (.branch 9 (.leaf r) (.branch 10 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aN,⟨aL,aF⟩⟩,⟨⟨aI,aM⟩,⟨aG,aK⟩⟩⟩,⟨⟨aJ,⟨aD,aH⟩⟩,⟨⟨ap,aq⟩,⟨aj,av⟩⟩⟩⟩,⟨⟨⟨ak,⟨aC,ao⟩⟩,⟨⟨aw,a9⟩,⟨aA,ai⟩⟩⟩,⟨⟨⟨am,al⟩,⟨aB,a8⟩⟩,⟨⟨ab,aQ⟩,⟨aP,aO⟩⟩⟩⟩⟩
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aN:(0<=(-4)+((2:ℤ)^l)/\0<=4+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aL:0<=i:=by omega
  have aF:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aI:0<=1+(-e):=by clear * - eu;omega
  have aM:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aG:0<=r:=by clear * - rn;omega
  have aK:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aJ:(0<=g+(-32)*(g/32)/\0<=(-g)+(32)*(g/32)):=by clear * - gd;omega
  have aD:(0<=((2:ℤ)^l*D)+(-4)*(((2:ℤ)^l*D)/4)/\0<=(-((2:ℤ)^l*D))+(4)*(((2:ℤ)^l*D)/4)):=by clear * - ds;omega
  have aH:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have ap:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aq:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have aj:0<=((2:ℤ)^l*D)+(-g)+i+r:=by clear * - lg;omega
  have av:(0<=(-v)\/0<=(-2)+r):=by clear * - vr iv ii vn;omega
  have ak:0<=(-1)+(-0xc645b64149d)*((2:ℤ)^l*D)+(0xd29c4610f58)*e+(0xbd365b61be9)*g+(-35137115693750)*i+(-0xc645b64149d)*k+(-0xc645b64149d)*r+(54500678193780)*v+(2725033909689)*w:=by clear * - bad;omega
  have aC:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  have ao:(0<=(-e)\/0<=(-1)+e):=by omega
  have aw:(0<=1+(-k)\/0<=(-2)+k):=by omega
  have a9:(0<=(-v)\/0<=(-1)+v):=by omega
  have aA:(0<=7+(-(((2:ℤ)^l*D)/4))\/0<=(-8)+(((2:ℤ)^l*D)/4)):=by omega
  have ai:(0<=(-w)\/0<=(-1)+w):=by omega
  have am:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by omega
  have al:(0<=6+(-(((2:ℤ)^l*D)/4))\/0<=(-7)+(((2:ℤ)^l*D)/4)):=by omega
  have aB:(0<=4+(-k)\/0<=(-5)+k):=by omega
  have a8:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by omega
  have ab:(0<=1+(-(g/32))\/0<=(-2)+(g/32)):=by omega
  exact G75L1z12.cert (.branch 6 (.branch 3 (.branch 1 (.leaf ((2:ℤ)^l*D)) (.branch 2 (.leaf e) (.leaf ((2:ℤ)^l)))) (.branch 4 (.leaf g) (.branch 5 (.leaf ((r-e)/2)) (.leaf i)))) (.branch 9 (.branch 7 (.leaf k) (.branch 8 (.leaf (((2:ℤ)^l*D)/4)) (.leaf (g/32)))) (.branch 10 (.leaf r) (.branch 11 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aN,⟨aL,aF⟩⟩,⟨aI,⟨aM,aG⟩⟩⟩,⟨⟨aK,⟨aJ,aD⟩⟩,⟨⟨aH,ap⟩,⟨aq,aj⟩⟩⟩⟩,⟨⟨⟨av,⟨ak,aC⟩⟩,⟨ao,⟨aw,a9⟩⟩⟩,⟨⟨aA,⟨ai,am⟩⟩,⟨⟨al,aB⟩,⟨a8,ab⟩⟩⟩⟩⟩
 ·by_contra! bad
  have aN:(0<=(-4)+((2:ℤ)^l)/\0<=4+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aL:0<=i:=by omega
  have aF:0<=v:=by clear * - vn;omega
  have aI:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aM:0<=e:=by clear * - en;omega
  have aG:0<=1+(-e):=by clear * - eu;omega
  have aK:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aJ:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aD:0<=a:=by clear * - an;omega
  have aH:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have ap:(0<=k+(-4)*((k-r+w)/4)+(-r)+w/\0<=(-k)+(4)*((k-r+w)/4)+r+(-w)):=by clear * - td;omega
  have aq:(0<=g+(-32)*(g/32)/\0<=(-g)+(32)*(g/32)):=by clear * - gd;omega
  have aj:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have av:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have ak:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have aC:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have ao:(0<=(-v)\/(0<=(-1)+a/\0<=1+(-a))):=by clear * - va ii vn iv;omega
  have aw:0<=(-1)+(-0xc645b64149d)*((2:ℤ)^l*D)+(0xd29c4610f58)*e+(0xbd365b61be9)*g+(-35137115693750)*i+(-0xc645b64149d)*k+(-0xc645b64149d)*r+(54500678193780)*v+(2725033909689)*w:=by clear * - bad;omega
  have a9:(0<=(-e)\/0<=(-1)+e):=by omega
  have aA:(0<=(-i)\/0<=(-1)+i):=by omega
  have ai:(0<=10+(-((r-e)/2))\/0<=(-11)+((r-e)/2)):=by omega
  have am:(0<=10+(-((k-r+w)/4))\/0<=(-11)+((k-r+w)/4)):=by omega
  have al:(0<=(-a)\/0<=(-1)+a):=by omega
  have aB:(0<=22+(-k)\/0<=(-23)+k):=by omega
  have a8:(0<=1+(-(g/32))\/0<=(-2)+(g/32)):=by omega
  have ab:(0<=23+(-r)\/0<=(-24)+r):=by omega
  have aQ:(0<=20+(-k)\/0<=(-21)+k):=by omega
  have aP:(0<=12+(-((r-e)/2))\/0<=(-13)+((r-e)/2)):=by omega
  have aO:(0<=9+(-((k-r+w)/4))\/0<=(-10)+((k-r+w)/4)):=by omega
  have aR:(0<=11+(-((r-e)/2))\/0<=(-12)+((r-e)/2)):=by omega
  exact G75L1z13.cert (.branch 6 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf ((2:ℤ)^l*D)) (.leaf e))) (.branch 4 (.leaf ((2:ℤ)^l)) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf (g/32)))) (.branch 11 (.branch 10 (.leaf ((k-r+w)/4)) (.leaf r)) (.branch 12 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aN,⟨aL,aF⟩⟩,⟨⟨aI,aM⟩,⟨aG,aK⟩⟩⟩,⟨⟨⟨aJ,aD⟩,⟨aH,ap⟩⟩,⟨⟨aq,aj⟩,⟨av,ak⟩⟩⟩⟩,⟨⟨⟨aC,⟨ao,aw⟩⟩,⟨⟨a9,aA⟩,⟨ai,am⟩⟩⟩,⟨⟨⟨al,aB⟩,⟨a8,ab⟩⟩,⟨⟨aQ,aP⟩,⟨aO,aR⟩⟩⟩⟩⟩
def long75_1_2:ueU:=⟨93966,209981,-107117,22044,-209970,1000003,-428833,209970,0⟩
theorem kzm {j l:ℕ} (lj:l+3<=j) (hl:l=2):long75_1_2.Good75 44541 464046 j l:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor T t0 special
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:4∣(2:ℤ)^l:=show (2:ℤ)^2∣2^l from pow_dvd_pow _ (by omega)
 have gd:32∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=4:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_1_2,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  have sp:=special g0
  try simp only [g0,lt_self_iff_false,if_false]
  by_contra! bad
  have aK:(0<=(-4)+((2:ℤ)^l)/\0<=4+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aI:0<=i:=by omega
  have aB:0<=v:=by clear * - vn;omega
  have aF:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aJ:0<=e:=by clear * - en;omega
  have aC:0<=1+(-e):=by clear * - eu;omega
  have aH:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aG:0<=r:=by clear * - rn;omega
  have aA:0<=i+k:=by clear * - ki;omega
  have aD:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have am:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have ao:(0<=((2:ℤ)^l*D)\/(0<=(-3)*((2:ℤ)^l)+(-k)+r+(-w)\/(0<=(-3)*((2:ℤ)^l)+k+(-r)+w\/((0<=(-((2:ℤ)^l))+k+(-r)+w/\0<=((2:ℤ)^l)+(-k)+r+(-w))\/(0<=((2:ℤ)^l)+k+(-r)+w/\0<=(-((2:ℤ)^l))+(-k)+r+(-w)))))):=by clear * - mov;omega
  have ab:0<=cash:=by clear * - pos;omega
  have ap:0<=34+cash+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have ai:(0<=g/\0<=(-g)):=by clear * - g0;omega
  have aw:0<=i+r+(-w):=by clear * - wi;omega
  have al:(0<=w\/0<=k+w):=by clear * - zero;omega
  have aq:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 iv ii vn;omega
  have a8:(0<=(-v)\/0<=(-w)):=by clear * - z3 iv ii vn;omega
  have av:(0<=(-v)\/(0<=w\/0<=(-1)+k+w)):=by clear * - z3 iv ii vn;omega
  have a9:(0<=(-i)+(-v)\/0<=(-e)):=by clear * - nd ii vn iv;omega
  have ak:(0<=(-r)\/(0<=(-2)+r\/(0<=(-w)\/(0<=(-2)+w\/0<=1+(-k))))):=by clear * - sh;omega
  have aj:0<=T:=by clear * - t0;omega
  have aQ:(0<=(-1)+r\/(0<=(-1)+(-w)\/(0<=(-1)+w\/(0<=(-1)+i\/(0<=(-1)+v\/(0<=(-5)+k\/(0<=3+(-k)\/0<=(-37)+(64)*T+cash))))))):=by clear * - sp rn ii vn;omega
  have aL:0<=(-1)+(-464046)*T+(-44541)*cash+(-209970)*((2:ℤ)^l*D)+(107117)*e+(209970)*g+(-1000003)*i+(-93966)*k+(-209981)*r+(428833)*v+(-22044)*w:=by clear * - bad g0;omega
  have aN:(0<=(-e)\/0<=(-1)+e):=by omega
  have aP:(0<=(-i)\/0<=(-1)+i):=by omega
  have aO:(0<=(-T)\/0<=(-1)+T):=by omega
  have aM:(0<=2+(-((r-e)/2))\/0<=(-3)+((r-e)/2)):=by omega
  have aS:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have aR:(0<=2+(-r)\/0<=(-3)+r):=by omega
  have aU:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  have aT:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by omega
  exact G75L1z20.cert (.branch 6 (.branch 3 (.branch 1 (.leaf T) (.branch 2 (.leaf cash) (.leaf ((2:ℤ)^l*D)))) (.branch 4 (.leaf e) (.branch 5 (.leaf ((2:ℤ)^l)) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 10 (.leaf r) (.branch 11 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨⟨aK,aI⟩,⟨aB,aF⟩⟩,⟨⟨aJ,aC⟩,⟨aH,aG⟩⟩⟩,⟨⟨⟨aA,aD⟩,⟨am,ao⟩⟩,⟨⟨ab,ap⟩,⟨ai,aw⟩⟩⟩⟩,⟨⟨⟨⟨al,aq⟩,⟨a8,av⟩⟩,⟨⟨a9,ak⟩,⟨aj,aQ⟩⟩⟩,⟨⟨⟨aL,aN⟩,⟨aP,aO⟩⟩,⟨⟨aM,aS⟩,⟨aR,⟨aU,aT⟩⟩⟩⟩⟩⟩
 have gp:0<g:=by omega
 clear special
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aK:0<=i:=by omega
  have aI:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aB:0<=1+(-e):=by clear * - eu;omega
  have aF:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aJ:0<=r:=by clear * - rn;omega
  have aC:0<=i+k:=by clear * - ki;omega
  have aH:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aG:0<=cash:=by clear * - pos;omega
  have aA:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aD:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have am:0<=(-4)*((g-(2:ℤ)^l*D)/4)+i+r:=by clear * - lg gd ds;omega
  have ao:(0<=(-v)\/0<=(-2)+r):=by clear * - vr iv ii vn;omega
  have ab:0<=T:=by clear * - t0;omega
  have ap:0<=(-1)+(-464046)*T+(-44541)*cash+(839880)*((g-(2:ℤ)^l*D)/4)+(107117)*e+(-1000003)*i+(-93966)*k+(-209981)*r+(428833)*v+(-22044)*w:=by clear * - bad gd ds;omega
  have ai:(0<=(-e)\/0<=(-1)+e):=by omega
  have aw:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have al:(0<=(-((g-(2:ℤ)^l*D)/4))\/0<=(-1)+((g-(2:ℤ)^l*D)/4)):=by clear * - ii gd ds;omega
  have aq:(0<=(-v)\/0<=(-1)+v):=by omega
  have a8:(0<=1+k+(-r)\/0<=(-2)+(-k)+r):=by omega
  have av:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by omega
  have a9:(0<=1+(-((g-(2:ℤ)^l*D)/4))\/0<=(-2)+((g-(2:ℤ)^l*D)/4)):=by clear * - ii gd ds;omega
  have ak:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by omega
  have aj:(0<=4+(-k)\/0<=(-5)+k):=by omega
  exact G75L1z22.cert (.branch 5 (.branch 2 (.branch 1 (.leaf T) (.leaf cash)) (.branch 3 (.leaf ((g-(2:ℤ)^l*D)/4)) (.branch 4 (.leaf e) (.leaf ((r-e)/2))))) (.branch 7 (.branch 6 (.leaf i) (.leaf k)) (.branch 8 (.leaf r) (.branch 9 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aK,aI⟩,⟨aB,⟨aF,aJ⟩⟩⟩,⟨⟨aC,⟨aH,aG⟩⟩,⟨aA,⟨aD,am⟩⟩⟩⟩,⟨⟨⟨ao,⟨ab,ap⟩⟩,⟨ai,⟨aw,al⟩⟩⟩,⟨⟨aq,⟨a8,av⟩⟩,⟨a9,⟨ak,aj⟩⟩⟩⟩⟩
 ·by_contra! bad
  have aK:(0<=(-4)+((2:ℤ)^l)/\0<=4+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aI:0<=i:=by omega
  have aB:0<=v:=by clear * - vn;omega
  have aF:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aJ:0<=e:=by clear * - en;omega
  have aC:0<=1+(-e):=by clear * - eu;omega
  have aH:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aG:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aA:0<=a:=by clear * - an;omega
  have aD:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have am:0<=cash:=by clear * - pos;omega
  have ao:0<=34+cash+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have ab:(0<=k+(-4)*((k-r+w)/4)+(-r)+w/\0<=(-k)+(4)*((k-r+w)/4)+r+(-w)):=by clear * - td;omega
  have ap:(0<=g+(-32)*(g/32)/\0<=(-g)+(32)*(g/32)):=by clear * - gd;omega
  have ai:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have aw:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have al:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have aq:0<=T:=by clear * - t0;omega
  have a8:0<=(-1)+(-464046)*T+(-44541)*cash+(-209970)*((2:ℤ)^l*D)+(107117)*e+(209970)*g+(-1000003)*i+(-93966)*k+(-209981)*r+(428833)*v+(-22044)*w:=by clear * - bad;omega
  have av:(0<=20+(-k)\/0<=(-21)+k):=by omega
  have a9:(0<=10+(-((k-r+w)/4))\/0<=(-11)+((k-r+w)/4)):=by omega
  have ak:(0<=11+(-((r-e)/2))\/0<=(-12)+((r-e)/2)):=by omega
  have aj:(0<=(-v)\/0<=(-1)+v):=by omega
  have aQ:(0<=22+(-r)\/0<=(-23)+r):=by omega
  have aL:(0<=41+(-w)\/0<=(-42)+w):=by omega
  have aN:(0<=(-a)\/0<=(-1)+a):=by omega
  have aP:(0<=32+(-g)\/0<=(-33)+g):=by omega
  have aO:(0<=1+(-(g/32))\/0<=(-2)+(g/32)):=by omega
  have aM:(0<=10+(-((r-e)/2))\/0<=(-11)+((r-e)/2)):=by omega
  exact G75L1z23.cert (.branch 7 (.branch 3 (.branch 1 (.leaf T) (.branch 2 (.leaf a) (.leaf cash))) (.branch 5 (.branch 4 (.leaf ((2:ℤ)^l*D)) (.leaf e)) (.branch 6 (.leaf ((2:ℤ)^l)) (.leaf g)))) (.branch 11 (.branch 9 (.branch 8 (.leaf ((r-e)/2)) (.leaf i)) (.branch 10 (.leaf k) (.leaf (g/32)))) (.branch 13 (.branch 12 (.leaf ((k-r+w)/4)) (.leaf r)) (.branch 14 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aK,⟨aI,aB⟩⟩,⟨⟨aF,aJ⟩,⟨aC,aH⟩⟩⟩,⟨⟨aG,⟨aA,aD⟩⟩,⟨⟨am,ao⟩,⟨ab,ap⟩⟩⟩⟩,⟨⟨⟨ai,⟨aw,al⟩⟩,⟨⟨aq,a8⟩,⟨av,a9⟩⟩⟩,⟨⟨⟨ak,aj⟩,⟨aQ,aL⟩⟩,⟨⟨aN,aP⟩,⟨aO,aM⟩⟩⟩⟩⟩
def long75_2_0:ueU:=⟨21,21,17,-4,-21,42,-84,21,0⟩
theorem kzn {j l:ℕ} (lj:l+3<=j) (hl:l=3):long75_2_0.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_2_0,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aC:0<=i:=by omega
  have aA:0<=1+(-i)+(-v):=by clear * - iv;omega
  have am:0<=1+(-e):=by clear * - eu;omega
  have aq:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aB:0<=r:=by clear * - rn;omega
  have ao:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aw:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have av:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have al:0<=(-8)*((g-(2:ℤ)^l*D)/8)+i+r:=by clear * - lg gd ds;omega
  have ap:0<=(-1)+(168)*((g-(2:ℤ)^l*D)/8)+(-17)*e+(-42)*i+(-21)*k+(-21)*r+(84)*v+(4)*w:=by clear * - bad gd ds;omega
  have ab:(0<=(-i)\/0<=(-1)+i):=by omega
  have ai:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-v)\/0<=(-1)+v):=by omega
  have aj:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have a9:(0<=1+(-k)\/0<=(-2)+k):=by omega
  have ak:(0<=(-((g-(2:ℤ)^l*D)/8))\/0<=(-1)+((g-(2:ℤ)^l*D)/8)):=by clear * - ii gd ds;omega
  exact G75L2z02.cert (.branch 4 (.branch 2 (.branch 1 (.leaf ((g-(2:ℤ)^l*D)/8)) (.leaf e)) (.branch 3 (.leaf ((r-e)/2)) (.leaf i))) (.branch 6 (.branch 5 (.leaf k) (.leaf r)) (.branch 7 (.leaf v) (.leaf w)))) ⟨⟨⟨⟨aC,aA⟩,⟨am,aq⟩⟩,⟨⟨aB,ao⟩,⟨aw,av⟩⟩⟩,⟨⟨⟨al,ap⟩,⟨ab,ai⟩⟩,⟨⟨a8,aj⟩,⟨a9,ak⟩⟩⟩⟩
 ·by_contra! bad
  have aC:(0<=(-8)+((2:ℤ)^l)/\0<=8+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aA:0<=i:=by omega
  have am:0<=v:=by clear * - vn;omega
  have aq:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aB:0<=e:=by clear * - en;omega
  have ao:0<=1+(-e):=by clear * - eu;omega
  have aw:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have av:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have al:0<=a:=by clear * - an;omega
  have ap:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have ab:(0<=k+(-8)*((k-r+w)/8)+(-r)+w/\0<=(-k)+(8)*((k-r+w)/8)+r+(-w)):=by clear * - td;omega
  have ai:(0<=g+(-64)*(g/64)/\0<=(-g)+(64)*(g/64)):=by clear * - gd;omega
  have a8:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have aj:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have a9:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have ak:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have aO:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - wp;omega
  have aT:0<=(-1)+(-21)*((2:ℤ)^l*D)+(-17)*e+(21)*g+(-42)*i+(-21)*k+(-21)*r+(84)*v+(4)*w:=by clear * - bad;omega
  have aH:(0<=10+(-((k-r+w)/8))\/0<=(-11)+((k-r+w)/8)):=by omega
  have aU:(0<=40+(-k)\/0<=(-41)+k):=by omega
  have aJ:(0<=22+(-((r-e)/2))\/0<=(-23)+((r-e)/2)):=by omega
  have aN:(0<=(-i)\/0<=(-1)+i):=by omega
  have aM:(0<=46+(-r)\/0<=(-47)+r):=by omega
  have aW:(0<=39+(-k)\/0<=(-40)+k):=by omega
  have aD:(0<=(-a)\/0<=(-1)+a):=by omega
  have aI:(0<=82+(-w)\/0<=(-83)+w):=by omega
  have aR:(0<=64+(-g)\/0<=(-65)+g):=by omega
  have aP:(0<=(-e)\/0<=(-1)+e):=by omega
  have aG:(0<=41+(-k)\/0<=(-42)+k):=by omega
  have aK:(0<=(-v)\/0<=(-1)+v):=by omega
  have aF:(0<=9+(-((k-r+w)/8))\/0<=(-10)+((k-r+w)/8)):=by omega
  have aQ:(0<=2+(-a)\/0<=(-3)+a):=by omega
  have aL:(0<=1+(-(g/64))\/0<=(-2)+(g/64)):=by omega
  have aS:(0<=1+(-a)\/0<=(-2)+a):=by omega
  have aV:(0<=21+(-((r-e)/2))\/0<=(-22)+((r-e)/2)):=by omega
  exact G75L2z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf ((2:ℤ)^l*D)) (.leaf e))) (.branch 4 (.leaf ((2:ℤ)^l)) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf (g/64)))) (.branch 11 (.branch 10 (.leaf ((k-r+w)/8)) (.leaf r)) (.branch 12 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨⟨aC,aA⟩,⟨am,aq⟩⟩,⟨⟨aB,ao⟩,⟨aw,av⟩⟩⟩,⟨⟨⟨al,ap⟩,⟨ab,ai⟩⟩,⟨⟨a8,aj⟩,⟨a9,⟨ak,aO⟩⟩⟩⟩⟩,⟨⟨⟨⟨aT,aH⟩,⟨aU,aJ⟩⟩,⟨⟨aN,aM⟩,⟨aW,⟨aD,aI⟩⟩⟩⟩,⟨⟨⟨aR,aP⟩,⟨aG,aK⟩⟩,⟨⟨aF,aQ⟩,⟨aL,⟨aS,aV⟩⟩⟩⟩⟩⟩
def long75_2_1:ueU:=⟨0xc645b64149d,0xc645b64149d,-0xd29c4610f58,-2725033909689,-0xbd365b61be9,35137115693750,-54500678193780,0xc645b64149d,0⟩
theorem kzp {j l:ℕ} (lj:l+3<=j) (hl:l=3):long75_2_1.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_2_1,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  by_contra! bad
  have aQ:(0<=(-8)+((2:ℤ)^l)/\0<=8+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aO:0<=i:=by omega
  have aI:0<=v:=by clear * - vn;omega
  have aL:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aP:0<=1+(-e):=by clear * - eu;omega
  have aJ:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aN:0<=r:=by clear * - rn;omega
  have aM:0<=i+k:=by clear * - ki;omega
  have aH:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aK:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have aw:(0<=((2:ℤ)^l*D)\/(0<=(-3)*((2:ℤ)^l)+(-k)+r+(-w)\/(0<=(-3)*((2:ℤ)^l)+k+(-r)+w\/((0<=(-((2:ℤ)^l))+k+(-r)+w/\0<=((2:ℤ)^l)+(-k)+r+(-w))\/(0<=((2:ℤ)^l)+k+(-r)+w/\0<=(-((2:ℤ)^l))+(-k)+r+(-w)))))):=by clear * - mov;omega
  have aA:(0<=k+(-8)*((k-r+w)/8)+(-r)+w/\0<=(-k)+(8)*((k-r+w)/8)+r+(-w)):=by clear * - td;omega
  have ak:(0<=g/\0<=(-g)):=by clear * - g0;omega
  have aB:0<=i+r+(-w):=by clear * - wi;omega
  have al:(0<=w\/0<=k+w):=by clear * - zero;omega
  have aG:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 iv ii vn;omega
  have ap:(0<=(-v)\/0<=(-w)):=by clear * - z3 iv ii vn;omega
  have aC:(0<=(-v)\/(0<=w\/0<=(-1)+k+w)):=by clear * - z3 iv ii vn;omega
  have ab:(0<=(-i)+(-v)\/0<=(-e)):=by clear * - nd ii vn iv;omega
  have aD:(0<=(-r)\/(0<=(-2)+r\/(0<=(-w)\/(0<=(-2)+w\/0<=1+(-k))))):=by clear * - sh;omega
  have aj:0<=(-1)+(-0xc645b64149d)*((2:ℤ)^l*D)+(0xd29c4610f58)*e+(0xbd365b61be9)*g+(-35137115693750)*i+(-0xc645b64149d)*k+(-0xc645b64149d)*r+(54500678193780)*v+(2725033909689)*w:=by clear * - bad g0;omega
  have ao:(0<=(-e)\/0<=(-1)+e):=by omega
  have am:(0<=(-i)\/0<=(-1)+i):=by omega
  have aF:(0<=1+(-k)\/0<=(-2)+k):=by omega
  have a8:(0<=4+(-((r-e)/2))\/0<=(-5)+((r-e)/2)):=by omega
  have ai:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have av:(0<=(-1)+(-((k-r+w)/8))\/0<=((k-r+w)/8)):=by omega
  have aq:(0<=(-7)+(-((2:ℤ)^l*D))\/0<=6+((2:ℤ)^l*D)):=by omega
  have a9:(0<=3+(-((r-e)/2))\/0<=(-4)+((r-e)/2)):=by omega
  exact G75L2z10.cert (.branch 5 (.branch 2 (.branch 1 (.leaf ((2:ℤ)^l*D)) (.leaf e)) (.branch 3 (.leaf ((2:ℤ)^l)) (.branch 4 (.leaf g) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf i) (.branch 7 (.leaf k) (.leaf ((k-r+w)/8)))) (.branch 9 (.leaf r) (.branch 10 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aQ,⟨aO,aI⟩⟩,⟨⟨aL,aP⟩,⟨aJ,aN⟩⟩⟩,⟨⟨aM,⟨aH,aK⟩⟩,⟨⟨aw,aA⟩,⟨ak,aB⟩⟩⟩⟩,⟨⟨⟨al,⟨aG,ap⟩⟩,⟨⟨aC,ab⟩,⟨aD,aj⟩⟩⟩,⟨⟨⟨ao,am⟩,⟨aF,a8⟩⟩,⟨⟨ai,av⟩,⟨aq,a9⟩⟩⟩⟩⟩
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·by_contra! bad
  have aQ:(0<=(-8)+((2:ℤ)^l)/\0<=8+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aO:0<=i:=by omega
  have aI:0<=v:=by clear * - vn;omega
  have aL:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aP:0<=1+(-e):=by clear * - eu;omega
  have aJ:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aN:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aM:0<=a:=by clear * - an;omega
  have aH:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have aK:(0<=k+(-8)*((k-r+w)/8)+(-r)+w/\0<=(-k)+(8)*((k-r+w)/8)+r+(-w)):=by clear * - td;omega
  have aw:(0<=g+(-64)*(g/64)/\0<=(-g)+(64)*(g/64)):=by clear * - gd;omega
  have aA:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have ak:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aB:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have al:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have aG:0<=(-1)+(-0xc645b64149d)*((2:ℤ)^l*D)+(0xd29c4610f58)*e+(0xbd365b61be9)*g+(-35137115693750)*i+(-0xc645b64149d)*k+(-0xc645b64149d)*r+(54500678193780)*v+(2725033909689)*w:=by clear * - bad;omega
  have ap:(0<=(-e)\/0<=(-1)+e):=by omega
  have aC:(0<=(-i)\/0<=(-1)+i):=by omega
  have ab:(0<=21+(-((r-e)/2))\/0<=(-22)+((r-e)/2)):=by omega
  have aD:(0<=10+(-((k-r+w)/8))\/0<=(-11)+((k-r+w)/8)):=by omega
  have aj:(0<=65+(-g)\/0<=(-66)+g):=by omega
  have ao:(0<=1+(-(g/64))\/0<=(-2)+(g/64)):=by omega
  have am:(0<=45+(-r)\/0<=(-46)+r):=by omega
  have aF:(0<=41+(-k)\/0<=(-42)+k):=by omega
  have a8:(0<=(-v)\/0<=(-1)+v):=by omega
  have ai:(0<=23+(-((r-e)/2))\/0<=(-24)+((r-e)/2)):=by omega
  have av:(0<=9+(-((k-r+w)/8))\/0<=(-10)+((k-r+w)/8)):=by omega
  have aq:(0<=22+(-((r-e)/2))\/0<=(-23)+((r-e)/2)):=by omega
  have a9:(0<=2+(-a)\/0<=(-3)+a):=by omega
  exact G75L2z13.cert (.branch 6 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf ((2:ℤ)^l*D)) (.leaf e))) (.branch 4 (.leaf ((2:ℤ)^l)) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf (g/64)))) (.branch 11 (.branch 10 (.leaf ((k-r+w)/8)) (.leaf r)) (.branch 12 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aQ,⟨aO,aI⟩⟩,⟨⟨aL,aP⟩,⟨aJ,aN⟩⟩⟩,⟨⟨aM,⟨aH,aK⟩⟩,⟨⟨aw,aA⟩,⟨ak,aB⟩⟩⟩⟩,⟨⟨⟨al,⟨aG,ap⟩⟩,⟨⟨aC,ab⟩,⟨aD,aj⟩⟩⟩,⟨⟨⟨ao,am⟩,⟨aF,a8⟩⟩,⟨⟨ai,av⟩,⟨aq,a9⟩⟩⟩⟩⟩
def long75_2_2:ueU:=⟨35516,160535,2701,35509,-160509,1000003,-176027,160509,0⟩
theorem kzF {j l:ℕ} (lj:l+3<=j) (hl:l=3):long75_2_2.Good72 33337 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:8∣(2:ℤ)^l:=show (2:ℤ)^3∣2^l from pow_dvd_pow _ (by omega)
 have gd:64∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=8:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_2_2,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aA:0<=i:=by omega
  have av:0<=1+(-i)+(-v):=by clear * - iv;omega
  have ak:0<=1+(-e):=by clear * - eu;omega
  have ao:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aw:0<=r:=by clear * - rn;omega
  have al:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aq:0<=cash:=by clear * - pos;omega
  have ap:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aj:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have am:0<=(-8)*((g-(2:ℤ)^l*D)/8)+i+r:=by clear * - lg gd ds;omega
  have a9:0<=(-1)+(-33337)*cash+(1284072)*((g-(2:ℤ)^l*D)/8)+(-2701)*e+(-1000003)*i+(-35516)*k+(-160535)*r+(176027)*v+(-35509)*w:=by clear * - bad gd ds;omega
  have ab:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ai:(0<=(-((g-(2:ℤ)^l*D)/8))\/0<=(-1)+((g-(2:ℤ)^l*D)/8)):=by clear * - ii gd ds;omega
  exact G75L2z22.cert (.branch 4 (.branch 2 (.branch 1 (.leaf cash) (.leaf ((g-(2:ℤ)^l*D)/8))) (.branch 3 (.leaf e) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf i) (.leaf k)) (.branch 7 (.leaf r) (.branch 8 (.leaf v) (.leaf w))))) ⟨⟨⟨aA,⟨av,ak⟩⟩,⟨⟨ao,aw⟩,⟨al,aq⟩⟩⟩,⟨⟨ap,⟨aj,am⟩⟩,⟨⟨a9,ab⟩,⟨a8,ai⟩⟩⟩⟩
 ·by_contra! bad
  have aA:(0<=(-8)+((2:ℤ)^l)/\0<=8+(-((2:ℤ)^l))):=by clear * - lh;omega
  have av:0<=i:=by omega
  have ak:0<=v:=by clear * - vn;omega
  have ao:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aw:0<=e:=by clear * - en;omega
  have al:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aq:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have ap:0<=a:=by clear * - an;omega
  have aj:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have am:0<=cash:=by clear * - pos;omega
  have a9:0<=34+cash+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have ab:(0<=k+(-8)*((k-r+w)/8)+(-r)+w/\0<=(-k)+(8)*((k-r+w)/8)+r+(-w)):=by clear * - td;omega
  have a8:(0<=g+(-64)*(g/64)/\0<=(-g)+(64)*(g/64)):=by clear * - gd;omega
  have ai:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have aF:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have aM:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have aI:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - wp;omega
  have aJ:0<=(-1)+(-33337)*cash+(-160509)*((2:ℤ)^l*D)+(-2701)*e+(160509)*g+(-1000003)*i+(-35516)*k+(-160535)*r+(176027)*v+(-35509)*w:=by clear * - bad;omega
  have aC:(0<=10+(-((k-r+w)/8))\/0<=(-11)+((k-r+w)/8)):=by omega
  have aK:(0<=1+(-(g/64))\/0<=(-2)+(g/64)):=by omega
  have aD:(0<=21+(-((r-e)/2))\/0<=(-22)+((r-e)/2)):=by omega
  have aH:(0<=(-e)\/0<=(-1)+e):=by omega
  have aG:(0<=45+(-k)\/0<=(-46)+k):=by omega
  have aL:(0<=42+(-r)\/0<=(-43)+r):=by omega
  have aB:(0<=(-v)\/0<=(-1)+v):=by omega
  exact G75L2z23.cert (.branch 7 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf cash) (.leaf ((2:ℤ)^l*D)))) (.branch 5 (.branch 4 (.leaf e) (.leaf ((2:ℤ)^l))) (.branch 6 (.leaf g) (.leaf ((r-e)/2))))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf k) (.leaf (g/64)))) (.branch 12 (.branch 11 (.leaf ((k-r+w)/8)) (.leaf r)) (.branch 13 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aA,⟨av,ak⟩⟩,⟨ao,⟨aw,al⟩⟩⟩,⟨⟨aq,⟨ap,aj⟩⟩,⟨am,⟨a9,ab⟩⟩⟩⟩,⟨⟨⟨a8,⟨ai,aF⟩⟩,⟨aM,⟨aI,aJ⟩⟩⟩,⟨⟨aC,⟨aK,aD⟩⟩,⟨⟨aH,aG⟩,⟨aL,aB⟩⟩⟩⟩⟩
def long75_3_0:ueU:=⟨459,2125,-408,459,-2125,2992,-2992,2125,2992⟩
theorem kzG {j l:ℕ} (lj:l+3<=j) (hl:l=4):long75_3_0.Good72 464 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=16:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_3_0,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·omega
 ·by_contra! bad
  have aT:(0<=(-16)+((2:ℤ)^l)/\0<=16+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aR:0<=i:=by omega
  have aL:0<=v:=by clear * - vn;omega
  have aO:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aS:0<=e:=by clear * - en;omega
  have aM:0<=1+(-e):=by clear * - eu;omega
  have aQ:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aP:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aK:0<=a:=by clear * - an;omega
  have aN:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have aC:0<=cash:=by clear * - pos;omega
  have aD:0<=34+cash+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have al:(0<=k+(-16)*((k-r+w)/16)+(-r)+w/\0<=(-k)+(16)*((k-r+w)/16)+r+(-w)):=by clear * - td;omega
  have aF:(0<=g+(-128)*(g/128)/\0<=(-g)+(128)*(g/128)):=by clear * - gd;omega
  have am:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have aJ:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have av:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have aG:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have ai:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - wp;omega
  have aH:0<=(-1)+(-464)*cash+(-2125)*((2:ℤ)^l*D)+(-2584)*e+(2125)*g+(-2992)*i+(-459)*k+(-2125)*r+(2992)*v+(-459)*w:=by clear * - bad;omega
  have ak:(0<=90+(-r)\/0<=(-91)+r):=by omega
  have aq:(0<=9+(-((k-r+w)/16))\/0<=(-10)+((k-r+w)/16)):=by omega
  have ap:(0<=42+(-((r-e)/2))\/0<=(-43)+((r-e)/2)):=by omega
  have aI:(0<=10+(-((k-r+w)/16))\/0<=(-11)+((k-r+w)/16)):=by omega
  have a8:(0<=(-i)\/0<=(-1)+i):=by omega
  have aj:(0<=166+(-w)\/0<=(-167)+w):=by omega
  have aB:(0<=(-e)\/0<=(-1)+e):=by omega
  have aw:(0<=6+(-cash)\/0<=(-7)+cash):=by omega
  have ab:(0<=1+(-a)\/0<=(-2)+a):=by omega
  have ao:(0<=90+(-k)\/0<=(-91)+k):=by omega
  have a9:(0<=128+(-g)\/0<=(-129)+g):=by omega
  have aA:(0<=1+(-(g/128))\/0<=(-2)+(g/128)):=by omega
  exact G75L3z03.cert (.branch 7 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf cash) (.leaf ((2:ℤ)^l*D)))) (.branch 5 (.branch 4 (.leaf e) (.leaf ((2:ℤ)^l))) (.branch 6 (.leaf g) (.leaf ((r-e)/2))))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf k) (.leaf (g/128)))) (.branch 12 (.branch 11 (.leaf ((k-r+w)/16)) (.leaf r)) (.branch 13 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨⟨aT,aR⟩,⟨aL,aO⟩⟩,⟨⟨aS,aM⟩,⟨aQ,aP⟩⟩⟩,⟨⟨⟨aK,aN⟩,⟨aC,aD⟩⟩,⟨⟨al,aF⟩,⟨am,aJ⟩⟩⟩⟩,⟨⟨⟨⟨av,aG⟩,⟨ai,aH⟩⟩,⟨⟨ak,aq⟩,⟨ap,aI⟩⟩⟩,⟨⟨⟨a8,aj⟩,⟨aB,aw⟩⟩,⟨⟨ab,ao⟩,⟨a9,aA⟩⟩⟩⟩⟩
def long75_4_0:ueU:=⟨4327335,4327335,-8654670,-766705,-4327335,11231424,-17309340,4327335,12215300⟩
theorem kzH {j l:ℕ} (lj:l+3<=j) (hl:l=5):long75_4_0.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_4_0,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  by_contra! bad
  have aB:(0<=(-32)+((2:ℤ)^l)/\0<=32+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aw:0<=i:=by omega
  have al:0<=v:=by clear * - vn;omega
  have ap:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aA:0<=1+(-e):=by clear * - eu;omega
  have am:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have av:0<=r:=by clear * - rn;omega
  have aq:0<=i+k:=by clear * - ki;omega
  have ak:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have ao:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have ab:(0<=((2:ℤ)^l*D)\/(0<=(-3)*((2:ℤ)^l)+(-k)+r+(-w)\/(0<=(-3)*((2:ℤ)^l)+k+(-r)+w\/((0<=(-((2:ℤ)^l))+k+(-r)+w/\0<=((2:ℤ)^l)+(-k)+r+(-w))\/(0<=((2:ℤ)^l)+k+(-r)+w/\0<=(-((2:ℤ)^l))+(-k)+r+(-w)))))):=by clear * - mov;omega
  have ai:(0<=k+(-32)*((k-r+w)/32)+(-r)+w/\0<=(-k)+(32)*((k-r+w)/32)+r+(-w)):=by clear * - td;omega
  have a8:(0<=g/\0<=(-g)):=by clear * - g0;omega
  have aj:0<=i+r+(-w):=by clear * - wi;omega
  have a9:(0<=w\/0<=k+w):=by clear * - zero;omega
  have aU:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 iv ii vn;omega
  have aN:(0<=(-v)\/0<=(-w)):=by clear * - z3 iv ii vn;omega
  have aR:(0<=(-v)\/(0<=w\/0<=(-1)+k+w)):=by clear * - z3 iv ii vn;omega
  have aG:(0<=(-i)+(-v)\/0<=(-e)):=by clear * - nd ii vn iv;omega
  have aS:(0<=(-r)\/(0<=(-2)+r\/(0<=(-w)\/(0<=(-2)+w\/0<=1+(-k))))):=by clear * - sh;omega
  have aI:0<=(-1)+(-4327335)*((2:ℤ)^l*D)+(8654670)*e+(4327335)*g+(-11231424)*i+(-4327335)*k+(-4327335)*r+(17309340)*v+(766705)*w:=by clear * - bad g0;omega
  have aM:(0<=(-e)\/0<=(-1)+e):=by omega
  have aL:(0<=(-i)\/0<=(-1)+i):=by omega
  have aT:(0<=1+(-k)\/0<=(-2)+k):=by omega
  have aC:(0<=16+(-((r-e)/2))\/0<=(-17)+((r-e)/2)):=by omega
  have aH:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have aQ:(0<=(-1)+(-((k-r+w)/32))\/0<=((k-r+w)/32)):=by omega
  have aO:(0<=(-31)+(-((2:ℤ)^l*D))\/0<=30+((2:ℤ)^l*D)):=by omega
  have aF:(0<=15+(-((r-e)/2))\/0<=(-16)+((r-e)/2)):=by omega
  have aJ:(0<=(-k)\/0<=(-1)+k):=by omega
  have aD:(0<=(-w)\/0<=(-1)+w):=by omega
  have aP:(0<=(-((k-r+w)/32))\/0<=(-1)+((k-r+w)/32)):=by omega
  have aK:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75L4z00.cert (.branch 5 (.branch 2 (.branch 1 (.leaf ((2:ℤ)^l*D)) (.leaf e)) (.branch 3 (.leaf ((2:ℤ)^l)) (.branch 4 (.leaf g) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf i) (.branch 7 (.leaf k) (.leaf ((k-r+w)/32)))) (.branch 9 (.leaf r) (.branch 10 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨⟨aB,aw⟩,⟨al,ap⟩⟩,⟨⟨aA,am⟩,⟨av,aq⟩⟩⟩,⟨⟨⟨ak,ao⟩,⟨ab,ai⟩⟩,⟨⟨a8,aj⟩,⟨a9,aU⟩⟩⟩⟩,⟨⟨⟨⟨aN,aR⟩,⟨aG,aS⟩⟩,⟨⟨aI,aM⟩,⟨aL,aT⟩⟩⟩,⟨⟨⟨aC,aH⟩,⟨aQ,aO⟩⟩,⟨⟨aF,aJ⟩,⟨aD,⟨aP,aK⟩⟩⟩⟩⟩⟩
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aB:0<=i:=by omega
  have aw:0<=1+(-i)+(-v):=by clear * - iv;omega
  have al:0<=1+(-e):=by clear * - eu;omega
  have ap:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aA:0<=r:=by clear * - rn;omega
  have am:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have av:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aq:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have ak:0<=(-32)*((g-(2:ℤ)^l*D)/32)+i+r:=by clear * - lg gd ds;omega
  have ao:0<=(-1)+(138474720)*((g-(2:ℤ)^l*D)/32)+(-3560630)*e+(-11231424)*i+(-4327335)*k+(-4327335)*r+(17309340)*v+(766705)*w:=by clear * - bad gd ds;omega
  have ab:(0<=(-e)\/0<=(-1)+e):=by omega
  have ai:(0<=(-v)\/0<=(-1)+v):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have aj:(0<=1+(-k)\/0<=(-2)+k):=by omega
  have a9:(0<=(-((g-(2:ℤ)^l*D)/32))\/0<=(-1)+((g-(2:ℤ)^l*D)/32)):=by clear * - ii gd ds;omega
  exact G75L4z02.cert (.branch 4 (.branch 2 (.branch 1 (.leaf ((g-(2:ℤ)^l*D)/32)) (.leaf e)) (.branch 3 (.leaf ((r-e)/2)) (.leaf i))) (.branch 6 (.branch 5 (.leaf k) (.leaf r)) (.branch 7 (.leaf v) (.leaf w)))) ⟨⟨⟨aB,⟨aw,al⟩⟩,⟨⟨ap,aA⟩,⟨am,av⟩⟩⟩,⟨⟨⟨aq,ak⟩,⟨ao,ab⟩⟩,⟨⟨ai,a8⟩,⟨aj,a9⟩⟩⟩⟩
 ·by_contra! bad
  have aB:(0<=(-32)+((2:ℤ)^l)/\0<=32+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aw:0<=i:=by omega
  have al:0<=v:=by clear * - vn;omega
  have ap:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aA:0<=e:=by clear * - en;omega
  have am:0<=1+(-e):=by clear * - eu;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aq:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have ak:0<=a:=by clear * - an;omega
  have ao:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have ab:(0<=k+(-32)*((k-r+w)/32)+(-r)+w/\0<=(-k)+(32)*((k-r+w)/32)+r+(-w)):=by clear * - td;omega
  have ai:(0<=g+(-256)*(g/256)/\0<=(-g)+(256)*(g/256)):=by clear * - gd;omega
  have a8:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have aj:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have a9:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have aU:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have aN:0<=(-1)+(-4327335)*((2:ℤ)^l*D)+(-3560630)*e+(4327335)*g+(-11231424)*i+(-4327335)*k+(-4327335)*r+(17309340)*v+(766705)*w:=by clear * - bad;omega
  have aR:(0<=10+(-((k-r+w)/32))\/0<=(-11)+((k-r+w)/32)):=by omega
  have aG:(0<=178+(-r)\/0<=(-179)+r):=by omega
  have aS:(0<=90+(-((r-e)/2))\/0<=(-91)+((r-e)/2)):=by omega
  have aI:(0<=(-i)\/0<=(-1)+i):=by omega
  have aM:(0<=166+(-k)\/0<=(-167)+k):=by omega
  have aL:(0<=9+(-((k-r+w)/32))\/0<=(-10)+((k-r+w)/32)):=by omega
  have aT:(0<=332+(-w)\/0<=(-333)+w):=by omega
  have aC:(0<=(-e)\/0<=(-1)+e):=by omega
  have aH:(0<=(-v)\/0<=(-1)+v):=by omega
  have aQ:(0<=89+(-((r-e)/2))\/0<=(-90)+((r-e)/2)):=by omega
  have aO:(0<=(-a)\/0<=(-1)+a):=by omega
  have aF:(0<=256+(-g)\/0<=(-257)+g):=by omega
  have aJ:(0<=165+(-k)\/0<=(-166)+k):=by omega
  have aD:(0<=169+(-k)\/0<=(-170)+k):=by omega
  have aP:(0<=334+(-w)\/0<=(-335)+w):=by omega
  have aK:(0<=258+(-g)\/0<=(-259)+g):=by omega
  have aV:(0<=257+(-g)\/0<=(-258)+g):=by omega
  have aW:(0<=1+(-(g/256))\/0<=(-2)+(g/256)):=by omega
  exact G75L4z03.cert (.branch 6 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf ((2:ℤ)^l*D)) (.leaf e))) (.branch 4 (.leaf ((2:ℤ)^l)) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf (g/256)))) (.branch 11 (.branch 10 (.leaf ((k-r+w)/32)) (.leaf r)) (.branch 12 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨⟨aB,aw⟩,⟨al,ap⟩⟩,⟨⟨aA,am⟩,⟨av,aq⟩⟩⟩,⟨⟨⟨ak,ao⟩,⟨ab,ai⟩⟩,⟨⟨a8,aj⟩,⟨a9,⟨aU,aN⟩⟩⟩⟩⟩,⟨⟨⟨⟨aR,aG⟩,⟨aS,aI⟩⟩,⟨⟨aM,aL⟩,⟨aT,⟨aC,aH⟩⟩⟩⟩,⟨⟨⟨aQ,aO⟩,⟨aF,aJ⟩⟩,⟨⟨aD,aP⟩,⟨aK,⟨aV,aW⟩⟩⟩⟩⟩⟩
def long75_4_1:ueU:=⟨8686971,8686971,-17373942,-1539133,-8686971,22002864,-34747884,8686971,24521780⟩
theorem kzI {j l:ℕ} (lj:l+3<=j) (hl:l=5):long75_4_1.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:32∣(2:ℤ)^l:=show (2:ℤ)^5∣2^l from pow_dvd_pow _ (by omega)
 have gd:256∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=32:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_4_1,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  by_contra! bad
  have aB:(0<=(-32)+((2:ℤ)^l)/\0<=32+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aw:0<=i:=by omega
  have al:0<=v:=by clear * - vn;omega
  have ap:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aA:0<=e:=by clear * - en;omega
  have am:0<=1+(-e):=by clear * - eu;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aq:0<=r:=by clear * - rn;omega
  have ak:0<=i+k:=by clear * - ki;omega
  have ao:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have ab:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have ai:(0<=((2:ℤ)^l*D)\/(0<=(-3)*((2:ℤ)^l)+(-k)+r+(-w)\/(0<=(-3)*((2:ℤ)^l)+k+(-r)+w\/((0<=(-((2:ℤ)^l))+k+(-r)+w/\0<=((2:ℤ)^l)+(-k)+r+(-w))\/(0<=((2:ℤ)^l)+k+(-r)+w/\0<=(-((2:ℤ)^l))+(-k)+r+(-w)))))):=by clear * - mov;omega
  have a8:(0<=k+(-32)*((k-r+w)/32)+(-r)+w/\0<=(-k)+(32)*((k-r+w)/32)+r+(-w)):=by clear * - td;omega
  have aj:(0<=g/\0<=(-g)):=by clear * - g0;omega
  have a9:0<=i+r+(-w):=by clear * - wi;omega
  have aV:(0<=w\/0<=k+w):=by clear * - zero;omega
  have aN:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 iv ii vn;omega
  have aS:(0<=(-v)\/0<=(-w)):=by clear * - z3 iv ii vn;omega
  have aG:(0<=(-v)\/(0<=w\/0<=(-1)+k+w)):=by clear * - z3 iv ii vn;omega
  have aT:(0<=(-i)+(-v)\/0<=(-e)):=by clear * - nd ii vn iv;omega
  have aI:(0<=(-r)\/(0<=(-2)+r\/(0<=(-w)\/(0<=(-2)+w\/0<=1+(-k))))):=by clear * - sh;omega
  have aM:0<=(-1)+(-8686971)*((2:ℤ)^l*D)+(17373942)*e+(8686971)*g+(-22002864)*i+(-8686971)*k+(-8686971)*r+(34747884)*v+(1539133)*w:=by clear * - bad g0;omega
  have aL:(0<=(-e)\/0<=(-1)+e):=by omega
  have aU:(0<=(-i)\/0<=(-1)+i):=by omega
  have aC:(0<=1+(-k)\/0<=(-2)+k):=by omega
  have aH:(0<=33+(-r)\/0<=(-34)+r):=by omega
  have aQ:(0<=16+(-((r-e)/2))\/0<=(-17)+((r-e)/2)):=by omega
  have aO:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have aF:(0<=(-1)+(-((k-r+w)/32))\/0<=((k-r+w)/32)):=by omega
  have aJ:(0<=(-31)+(-((2:ℤ)^l*D))\/0<=30+((2:ℤ)^l*D)):=by omega
  have aD:(0<=15+(-((r-e)/2))\/0<=(-16)+((r-e)/2)):=by omega
  have aP:(0<=(-k)\/0<=(-1)+k):=by omega
  have aK:(0<=(-w)\/0<=(-1)+w):=by omega
  have aR:(0<=(-((k-r+w)/32))\/0<=(-1)+((k-r+w)/32)):=by omega
  have aW:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  exact G75L4z10.cert (.branch 5 (.branch 2 (.branch 1 (.leaf ((2:ℤ)^l*D)) (.leaf e)) (.branch 3 (.leaf ((2:ℤ)^l)) (.branch 4 (.leaf g) (.leaf ((r-e)/2))))) (.branch 8 (.branch 6 (.leaf i) (.branch 7 (.leaf k) (.leaf ((k-r+w)/32)))) (.branch 9 (.leaf r) (.branch 10 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨⟨aB,aw⟩,⟨al,ap⟩⟩,⟨⟨aA,am⟩,⟨av,aq⟩⟩⟩,⟨⟨⟨ak,ao⟩,⟨ab,ai⟩⟩,⟨⟨a8,aj⟩,⟨a9,⟨aV,aN⟩⟩⟩⟩⟩,⟨⟨⟨⟨aS,aG⟩,⟨aT,aI⟩⟩,⟨⟨aM,aL⟩,⟨aU,⟨aC,aH⟩⟩⟩⟩,⟨⟨⟨aQ,aO⟩,⟨aF,aJ⟩⟩,⟨⟨aD,aP⟩,⟨aK,⟨aR,aW⟩⟩⟩⟩⟩⟩
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aB:0<=i:=by omega
  have aw:0<=1+(-i)+(-v):=by clear * - iv;omega
  have al:0<=1+(-e):=by clear * - eu;omega
  have ap:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aA:0<=r:=by clear * - rn;omega
  have am:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have av:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aq:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have ak:0<=(-32)*((g-(2:ℤ)^l*D)/32)+i+r:=by clear * - lg gd ds;omega
  have ao:0<=(-1)+(277983072)*((g-(2:ℤ)^l*D)/32)+(-7147838)*e+(-22002864)*i+(-8686971)*k+(-8686971)*r+(34747884)*v+(1539133)*w:=by clear * - bad gd ds;omega
  have ab:(0<=(-e)\/0<=(-1)+e):=by omega
  have ai:(0<=(-v)\/0<=(-1)+v):=by omega
  have a8:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have aj:(0<=1+(-k)\/0<=(-2)+k):=by omega
  have a9:(0<=(-((g-(2:ℤ)^l*D)/32))\/0<=(-1)+((g-(2:ℤ)^l*D)/32)):=by clear * - ii gd ds;omega
  exact G75L4z12.cert (.branch 4 (.branch 2 (.branch 1 (.leaf ((g-(2:ℤ)^l*D)/32)) (.leaf e)) (.branch 3 (.leaf ((r-e)/2)) (.leaf i))) (.branch 6 (.branch 5 (.leaf k) (.leaf r)) (.branch 7 (.leaf v) (.leaf w)))) ⟨⟨⟨aB,⟨aw,al⟩⟩,⟨⟨ap,aA⟩,⟨am,av⟩⟩⟩,⟨⟨⟨aq,ak⟩,⟨ao,ab⟩⟩,⟨⟨ai,a8⟩,⟨aj,a9⟩⟩⟩⟩
 ·by_contra! bad
  have aB:(0<=(-32)+((2:ℤ)^l)/\0<=32+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aw:0<=i:=by omega
  have al:0<=v:=by clear * - vn;omega
  have ap:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aA:0<=e:=by clear * - en;omega
  have am:0<=1+(-e):=by clear * - eu;omega
  have av:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aq:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have ak:0<=a:=by clear * - an;omega
  have ao:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have ab:(0<=k+(-32)*((k-r+w)/32)+(-r)+w/\0<=(-k)+(32)*((k-r+w)/32)+r+(-w)):=by clear * - td;omega
  have ai:(0<=g+(-256)*(g/256)/\0<=(-g)+(256)*(g/256)):=by clear * - gd;omega
  have a8:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have aj:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have a9:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have aV:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have aN:0<=(-1)+(-8686971)*((2:ℤ)^l*D)+(-7147838)*e+(8686971)*g+(-22002864)*i+(-8686971)*k+(-8686971)*r+(34747884)*v+(1539133)*w:=by clear * - bad;omega
  have aS:(0<=10+(-((k-r+w)/32))\/0<=(-11)+((k-r+w)/32)):=by omega
  have aG:(0<=178+(-r)\/0<=(-179)+r):=by omega
  have aT:(0<=166+(-k)\/0<=(-167)+k):=by omega
  have aI:(0<=(-e)\/0<=(-1)+e):=by omega
  have aM:(0<=332+(-w)\/0<=(-333)+w):=by omega
  have aL:(0<=(-i)\/0<=(-1)+i):=by omega
  have aU:(0<=90+(-((r-e)/2))\/0<=(-91)+((r-e)/2)):=by omega
  have aC:(0<=9+(-((k-r+w)/32))\/0<=(-10)+((k-r+w)/32)):=by omega
  have aH:(0<=89+(-((r-e)/2))\/0<=(-90)+((r-e)/2)):=by omega
  have aQ:(0<=257+(-g)\/0<=(-258)+g):=by omega
  have aO:(0<=(-a)\/0<=(-1)+a):=by omega
  have aF:(0<=256+(-g)\/0<=(-257)+g):=by omega
  have aJ:(0<=(-v)\/0<=(-1)+v):=by omega
  have aD:(0<=334+(-w)\/0<=(-335)+w):=by omega
  have aP:(0<=258+(-g)\/0<=(-259)+g):=by omega
  have aK:(0<=259+(-g)\/0<=(-260)+g):=by omega
  have aR:(0<=1+(-(g/256))\/0<=(-2)+(g/256)):=by omega
  exact G75L4z13.cert (.branch 6 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf ((2:ℤ)^l*D)) (.leaf e))) (.branch 4 (.leaf ((2:ℤ)^l)) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf (g/256)))) (.branch 11 (.branch 10 (.leaf ((k-r+w)/32)) (.leaf r)) (.branch 12 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨⟨aB,aw⟩,⟨al,ap⟩⟩,⟨⟨aA,am⟩,⟨av,aq⟩⟩⟩,⟨⟨⟨ak,ao⟩,⟨ab,ai⟩⟩,⟨⟨a8,aj⟩,⟨a9,⟨aV,aN⟩⟩⟩⟩⟩,⟨⟨⟨⟨aS,aG⟩,⟨aT,aI⟩⟩,⟨⟨aM,aL⟩,⟨aU,aC⟩⟩⟩,⟨⟨⟨aH,aQ⟩,⟨aO,aF⟩⟩,⟨⟨aJ,aD⟩,⟨aP,⟨aK,aR⟩⟩⟩⟩⟩⟩
def long75_5_0:ueU:=⟨94395,434130,-434130,94395,-434130,434130,-434130,434130,339735⟩
theorem kzJ {j l:ℕ} (lj:l+3<=j) (hl:l=6):long75_5_0.Good72 48986 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:64∣(2:ℤ)^l:=show (2:ℤ)^6∣2^l from pow_dvd_pow _ (by omega)
 have gd:512∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=64:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_5_0,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  by_contra! bad
  have aw:(0<=(-64)+((2:ℤ)^l)/\0<=64+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aq:0<=i:=by omega
  have aj:0<=v:=by clear * - vn;omega
  have am:0<=1+(-i)+(-v):=by clear * - iv;omega
  have av:0<=1+(-e):=by clear * - eu;omega
  have ak:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have ap:0<=r:=by clear * - rn;omega
  have ao:0<=i+k:=by clear * - ki;omega
  have ai:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have al:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have a9:(0<=((2:ℤ)^l*D)\/(0<=(-3)*((2:ℤ)^l)+(-k)+r+(-w)\/(0<=(-3)*((2:ℤ)^l)+k+(-r)+w\/((0<=(-((2:ℤ)^l))+k+(-r)+w/\0<=((2:ℤ)^l)+(-k)+r+(-w))\/(0<=((2:ℤ)^l)+k+(-r)+w/\0<=(-((2:ℤ)^l))+(-k)+r+(-w)))))):=by clear * - mov;omega
  have ab:0<=cash:=by clear * - pos;omega
  have a8:0<=34+cash+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have aK:(0<=k+(-64)*((k-r+w)/64)+(-r)+w/\0<=(-k)+(64)*((k-r+w)/64)+r+(-w)):=by clear * - td;omega
  have aF:(0<=g/\0<=(-g)):=by clear * - g0;omega
  have aO:0<=i+r+(-w):=by clear * - wi;omega
  have aI:(0<=w\/0<=k+w):=by clear * - zero;omega
  have aL:(0<=(-v)\/(0<=w\/0<=(-1)+k+w)):=by clear * - z3 iv ii vn;omega
  have aB:(0<=(-i)+(-v)\/0<=(-e)):=by clear * - nd ii vn iv;omega
  have aM:0<=(-1)+(-48986)*cash+(-434130)*((2:ℤ)^l*D)+(434130)*e+(434130)*g+(-434130)*i+(-94395)*k+(-434130)*r+(434130)*v+(-94395)*w:=by clear * - bad g0;omega
  have aD:(0<=(-e)\/0<=(-1)+e):=by omega
  have aH:(0<=(-k)\/0<=(-1)+k):=by omega
  have aG:(0<=(-v)\/0<=(-1)+v):=by omega
  have aN:(0<=(-((k-r+w)/64))\/0<=(-1)+((k-r+w)/64)):=by omega
  have aA:(0<=(-i)\/0<=(-1)+i):=by omega
  have aC:(0<=31+(-((r-e)/2))\/0<=(-32)+((r-e)/2)):=by omega
  have aJ:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  exact G75L5z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf cash) (.branch 2 (.leaf ((2:ℤ)^l*D)) (.leaf e))) (.branch 4 (.leaf ((2:ℤ)^l)) (.branch 5 (.leaf g) (.leaf ((r-e)/2))))) (.branch 9 (.branch 7 (.leaf i) (.branch 8 (.leaf k) (.leaf ((k-r+w)/64)))) (.branch 10 (.leaf r) (.branch 11 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aw,⟨aq,aj⟩⟩,⟨am,⟨av,ak⟩⟩⟩,⟨⟨ap,⟨ao,ai⟩⟩,⟨⟨al,a9⟩,⟨ab,a8⟩⟩⟩⟩,⟨⟨⟨aK,⟨aF,aO⟩⟩,⟨⟨aI,aL⟩,⟨aB,aM⟩⟩⟩,⟨⟨aD,⟨aH,aG⟩⟩,⟨⟨aN,aA⟩,⟨aC,aJ⟩⟩⟩⟩⟩
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aw:0<=i:=by omega
  have aq:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aj:0<=1+(-e):=by clear * - eu;omega
  have am:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have av:0<=r:=by clear * - rn;omega
  have ak:0<=cash:=by clear * - pos;omega
  have ap:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have ao:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have ai:0<=(-64)*((g-(2:ℤ)^l*D)/64)+i+r:=by clear * - lg gd ds;omega
  have al:0<=(-1)+(-48986)*cash+(27784320)*((g-(2:ℤ)^l*D)/64)+(94395)*e+(-434130)*i+(-94395)*k+(-434130)*r+(434130)*v+(-94395)*w:=by clear * - bad gd ds;omega
  have a9:(0<=(-e)\/0<=(-1)+e):=by omega
  have ab:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have a8:(0<=(-((g-(2:ℤ)^l*D)/64))\/0<=(-1)+((g-(2:ℤ)^l*D)/64)):=by clear * - ii gd ds;omega
  exact G75L5z02.cert (.branch 4 (.branch 2 (.branch 1 (.leaf cash) (.leaf ((g-(2:ℤ)^l*D)/64))) (.branch 3 (.leaf e) (.leaf ((r-e)/2)))) (.branch 6 (.branch 5 (.leaf i) (.leaf k)) (.branch 7 (.leaf r) (.branch 8 (.leaf v) (.leaf w))))) ⟨⟨⟨aw,⟨aq,aj⟩⟩,⟨am,⟨av,ak⟩⟩⟩,⟨⟨ap,⟨ao,ai⟩⟩,⟨⟨al,a9⟩,⟨ab,a8⟩⟩⟩⟩
 ·by_contra! bad
  have aw:(0<=(-64)+((2:ℤ)^l)/\0<=64+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aq:0<=i:=by omega
  have aj:0<=v:=by clear * - vn;omega
  have am:0<=1+(-i)+(-v):=by clear * - iv;omega
  have av:0<=e:=by clear * - en;omega
  have ak:0<=1+(-e):=by clear * - eu;omega
  have ap:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have ao:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have ai:0<=a:=by clear * - an;omega
  have al:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have a9:0<=cash:=by clear * - pos;omega
  have ab:0<=34+cash+(31)*i+(-8)*k+(4)*w:=by clear * - floor;omega
  have a8:(0<=k+(-64)*((k-r+w)/64)+(-r)+w/\0<=(-k)+(64)*((k-r+w)/64)+r+(-w)):=by clear * - td;omega
  have aK:(0<=g+(-512)*(g/512)/\0<=(-g)+(512)*(g/512)):=by clear * - gd;omega
  have aF:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have aO:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have aI:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have aL:0<=(-1)+(-48986)*cash+(-434130)*((2:ℤ)^l*D)+(94395)*e+(434130)*g+(-434130)*i+(-94395)*k+(-434130)*r+(434130)*v+(-94395)*w:=by clear * - bad;omega
  have aB:(0<=179+(-((r-e)/2))\/0<=(-180)+((r-e)/2)):=by omega
  have aM:(0<=332+(-k)\/0<=(-333)+k):=by omega
  have aD:(0<=(-i)\/0<=(-1)+i):=by omega
  have aH:(0<=(-e)\/0<=(-1)+e):=by omega
  have aG:(0<=9+(-((k-r+w)/64))\/0<=(-10)+((k-r+w)/64)):=by omega
  have aN:(0<=178+(-((r-e)/2))\/0<=(-179)+((r-e)/2)):=by omega
  have aA:(0<=666+(-w)\/0<=(-667)+w):=by omega
  have aC:(0<=(-a)\/0<=(-1)+a):=by omega
  have aJ:(0<=512+(-g)\/0<=(-513)+g):=by omega
  have aR:(0<=10+(-((k-r+w)/64))\/0<=(-11)+((k-r+w)/64)):=by omega
  have aP:(0<=(-v)\/0<=(-1)+v):=by omega
  have aQ:(0<=1+(-(g/512))\/0<=(-2)+(g/512)):=by omega
  exact G75L5z03.cert (.branch 7 (.branch 3 (.branch 1 (.leaf a) (.branch 2 (.leaf cash) (.leaf ((2:ℤ)^l*D)))) (.branch 5 (.branch 4 (.leaf e) (.leaf ((2:ℤ)^l))) (.branch 6 (.leaf g) (.leaf ((r-e)/2))))) (.branch 10 (.branch 8 (.leaf i) (.branch 9 (.leaf k) (.leaf (g/512)))) (.branch 12 (.branch 11 (.leaf ((k-r+w)/64)) (.leaf r)) (.branch 13 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aw,⟨aq,aj⟩⟩,⟨⟨am,av⟩,⟨ak,ap⟩⟩⟩,⟨⟨⟨ao,ai⟩,⟨al,a9⟩⟩,⟨⟨ab,a8⟩,⟨aK,aF⟩⟩⟩⟩,⟨⟨⟨aO,⟨aI,aL⟩⟩,⟨⟨aB,aM⟩,⟨aD,aH⟩⟩⟩,⟨⟨⟨aG,aN⟩,⟨aA,aC⟩⟩,⟨⟨aJ,aR⟩,⟨aP,aQ⟩⟩⟩⟩⟩
def long75_7_0:ueU:=⟨32,32,-64,-5,-32,37,-128,32,0⟩
theorem kzK {j l:ℕ} (lj:l+3<=j) (hl:4<=l):long75_7_0.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_7_0,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have par:2∣k+w-e:=by clear * - er td;omega
  clear * - ii vn iv en eu er rn ki so bn td nd sh wi zero z3 zl g0 par
  have wk:-k<=w+i:=by omega
  have key:0<=64*k+27*w+37*i-64*e-128*v:=by
   clear * - ii vn iv en eu ki so bn nd zero z3 par wk
   by_cases hi:i=1
   ·have ee:=nd (.inl hi)
    by_cases h1:k= -1 <;> omega
   by_cases hv:v=1
   ·have ee:=nd (.inr hv)
    specialize z3 hv
    by_cases h2:k<=2 <;> omega
   by_cases h2:k<=1
   ·by_cases h0:k=0 <;> omega
   omega
  rcases zl with zl|zl
  ·by_cases hv:v=1
   ·omega
   by_cases hr:r=1
   ·omega
   omega
  ·clear * - key zl ii g0;omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aM:0<=i:=by omega
  have aK:0<=v:=by clear * - vn;omega
  have aD:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aH:0<=1+(-e):=by clear * - eu;omega
  have aL:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aF:0<=r:=by clear * - rn;omega
  have aJ:0<=i+k:=by clear * - ki;omega
  have aI:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aC:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aG:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have ao:0<=(-16)*((g-(2:ℤ)^l*D)/16)+i+r:=by clear * - lg gd ds;omega
  have ap:(0<=(-v)\/0<=(-2)+r):=by clear * - vr iv ii vn;omega
  have ai:0<=(-1)+(512)*((g-(2:ℤ)^l*D)/16)+(64)*e+(-37)*i+(-32)*k+(-32)*r+(128)*v+(5)*w:=by clear * - bad gd ds;omega
  have aq:(0<=(-e)\/0<=(-1)+e):=by omega
  have aj:(0<=(-i)\/0<=(-1)+i):=by omega
  have aB:(0<=(-((g-(2:ℤ)^l*D)/16))\/0<=(-1)+((g-(2:ℤ)^l*D)/16)):=by clear * - ii gd ds;omega
  have am:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have av:(0<=k+(-r)\/0<=(-1)+(-k)+r):=by omega
  have a9:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  have aw:(0<=(-v)\/0<=(-1)+v):=by omega
  have ab:(0<=(-4)+(2)*k+(-r)+(2)*w\/0<=3+(-2)*k+r+(-2)*w):=by omega
  have al:(0<=6+(-k)\/0<=(-7)+k):=by omega
  have ak:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by omega
  have aA:(0<=1+(-((g-(2:ℤ)^l*D)/16))\/0<=(-2)+((g-(2:ℤ)^l*D)/16)):=by clear * - ii gd ds;omega
  have a8:(0<=(-1)+(-k)\/0<=k):=by omega
  exact G75L7z02.cert (.branch 4 (.branch 2 (.branch 1 (.leaf ((g-(2:ℤ)^l*D)/16)) (.leaf e)) (.branch 3 (.leaf ((r-e)/2)) (.leaf i))) (.branch 6 (.branch 5 (.leaf k) (.leaf r)) (.branch 7 (.leaf v) (.leaf w)))) ⟨⟨⟨⟨aM,⟨aK,aD⟩⟩,⟨aH,⟨aL,aF⟩⟩⟩,⟨⟨aJ,⟨aI,aC⟩⟩,⟨aG,⟨ao,ap⟩⟩⟩⟩,⟨⟨⟨ai,⟨aq,aj⟩⟩,⟨aB,⟨am,av⟩⟩⟩,⟨⟨a9,⟨aw,ab⟩⟩,⟨⟨al,ak⟩,⟨aA,a8⟩⟩⟩⟩⟩
 ·by_contra! bad
  have aM:0<=i:=by omega
  have aK:0<=v:=by clear * - vn;omega
  have aD:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aH:0<=1+(-e):=by clear * - eu;omega
  have aL:(0<=(3*r-2*g)+(-e)+(-2)*((3*r-2*g-e)/2)/\0<=(-(3*r-2*g))+e+(2)*((3*r-2*g-e)/2)):=by clear * - er gd;omega
  have aF:0<=(2)*(3*k-2*g)+(-(3*w-4*g))+(9)*i+(-12)*v:=by clear * - so bn;omega
  have aJ:0<=a:=by clear * - an;omega
  have aI:0<=(8*((2:ℤ)^l*D)+g):=by clear * - lo upp;omega
  have aC:(0<=(3*k-2*g)+(-(3*r-2*g))+(3*w-4*g)+(-16)*((3*(k-r+w)-4*g)/16)/\0<=(-(3*k-2*g))+(3*r-2*g)+(-(3*w-4*g))+(16)*((3*(k-r+w)-4*g)/16)):=by clear * - td gd;omega
  have aG:(0<=(3*k-2*g)+(-(3*r-2*g))+(-3)*(k-r)/\0<=(-(3*k-2*g))+(3*r-2*g)+(3)*(k-r)):=by clear * - gd;omega
  have ao:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have ap:(0<=(3*r-2*g)+(3*w-4*g)+(-3)*a/\0<=(-(3*r-2*g))+(-(3*w-4*g))+(3)*a):=by clear * - wm;omega
  have ai:0<=(2)*(3*r-2*g)+(-(3*w-4*g))+(3)*i+(-12)*v:=by clear * - wv;omega
  have aq:0<=6+(4)*(3*r-2*g)+(-5)*(3*w-4*g)+(-6)*e+(15)*i:=by clear * - wp;omega
  have aj:0<=(-3)+(-12)*(8*((2:ℤ)^l*D)+g)+(-32)*(3*k-2*g)+(-32)*(3*r-2*g)+(5)*(3*w-4*g)+(192)*e+(-111)*i+(384)*v:=by clear * - bad;omega
  have aB:(0<=(-i)\/0<=(-1)+i):=by omega
  have am:(0<=(-e)\/0<=(-1)+e):=by omega
  have av:(0<=(-1)+(-((3*r-2*g-e)/2))\/0<=((3*r-2*g-e)/2)):=by omega
  have a9:(0<=(-a)\/0<=(-1)+a):=by omega
  have aw:(0<=(-1)+(-(k-r))\/0<=(k-r)):=by omega
  have ab:(0<=(-1)+(-((3*(k-r+w)-4*g)/16))\/0<=((3*(k-r+w)-4*g)/16)):=by omega
  have al:(0<=6+(-(3*r-2*g))\/0<=(-7)+(3*r-2*g)):=by omega
  have ak:(0<=(-3)+(-(3*k-2*g))\/0<=2+(3*k-2*g)):=by omega
  have aA:(0<=(-4)+(-(k-r))\/0<=3+(k-r)):=by omega
  have a8:(0<=3+(-((3*r-2*g-e)/2))\/0<=(-4)+((3*r-2*g-e)/2)):=by omega
  have aS:(0<=(-5)+(-(3*k-2*g))\/0<=4+(3*k-2*g)):=by omega
  have aZ:(0<=(-v)\/0<=(-1)+v):=by omega
  have aX:(0<=(-3)+(-((3*(k-r+w)-4*g)/16))\/0<=2+((3*(k-r+w)-4*g)/16)):=by omega
  have aP:(0<=1+(-(3*k-2*g))\/0<=(-2)+(3*k-2*g)):=by omega
  have aT:(0<=4+(-((3*r-2*g-e)/2))\/0<=(-5)+((3*r-2*g-e)/2)):=by omega
  have aO:(0<=(-2)+(-((3*(k-r+w)-4*g)/16))\/0<=1+((3*(k-r+w)-4*g)/16)):=by omega
  have aY:(0<=(-16)+(-(3*w-4*g))\/0<=15+(3*w-4*g)):=by omega
  have aU:(0<=(-3)+(-(k-r))\/0<=2+(k-r)):=by omega
  have a_:(0<=(-(k-r))\/0<=(-1)+(k-r)):=by omega
  have ba:(0<=(-((3*(k-r+w)-4*g)/16))\/0<=(-1)+((3*(k-r+w)-4*g)/16)):=by omega
  have b7:(0<=1+(-((3*r-2*g-e)/2))\/0<=(-2)+((3*r-2*g-e)/2)):=by omega
  have aN:(0<=1+(-(k-r))\/0<=(-2)+(k-r)):=by omega
  have aQ:(0<=2+(-(3*k-2*g))\/0<=(-3)+(3*k-2*g)):=by omega
  have aW:(0<=5+(-((3*r-2*g-e)/2))\/0<=(-6)+((3*r-2*g-e)/2)):=by omega
  have be:(0<=2+(-((3*r-2*g-e)/2))\/0<=(-3)+((3*r-2*g-e)/2)):=by omega
  have b9:(0<=2+(-a)\/0<=(-3)+a):=by omega
  have aR:(0<=1+(-a)\/0<=(-2)+a):=by omega
  have aV:(0<=(-((3*r-2*g-e)/2))\/0<=(-1)+((3*r-2*g-e)/2)):=by omega
  exact G75L7z03.cert (.branch 5 (.branch 2 (.branch 1 (.leaf (8*((2:ℤ)^l*D)+g)) (.leaf (3*k-2*g))) (.branch 3 (.leaf (3*r-2*g)) (.branch 4 (.leaf (3*w-4*g)) (.leaf a)))) (.branch 8 (.branch 6 (.leaf e) (.branch 7 (.leaf i) (.leaf (k-r)))) (.branch 9 (.leaf ((3*(k-r+w)-4*g)/16)) (.branch 10 (.leaf v) (.leaf ((3*r-2*g-e)/2)))))) ⟨⟨⟨⟨⟨aM,aK⟩,⟨aD,⟨aH,aL⟩⟩⟩,⟨⟨aF,aJ⟩,⟨aI,⟨aC,aG⟩⟩⟩⟩,⟨⟨⟨ao,ap⟩,⟨ai,⟨aq,aj⟩⟩⟩,⟨⟨aB,⟨am,av⟩⟩,⟨a9,⟨aw,ab⟩⟩⟩⟩⟩,⟨⟨⟨⟨al,ak⟩,⟨aA,⟨a8,aS⟩⟩⟩,⟨⟨aZ,⟨aX,aP⟩⟩,⟨aT,⟨aO,aY⟩⟩⟩⟩,⟨⟨⟨aU,a_⟩,⟨ba,⟨b7,aN⟩⟩⟩,⟨⟨aQ,⟨aW,be⟩⟩,⟨b9,⟨aR,aV⟩⟩⟩⟩⟩⟩
def long75_7_1:ueU:=⟨108576,108576,-217152,-16965,-108576,280000,-434304,108576,0⟩
theorem kzL {j l:ℕ} (lj:l+3<=j) (hl:4<=l):long75_7_1.Good72 0 j l:=by
 refine ⟨by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:16∣(2:ℤ)^l:=show (2:ℤ)^4∣2^l from pow_dvd_pow _ (by omega)
 have gd:128∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(16:ℤ)<=2^l:=show (2:ℤ)^4<=2^l from pow_le_pow_right₀ (by decide) hl
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_7_1,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  try simp only [g0,lt_self_iff_false,if_false]
  have par:2∣k+w-e:=by clear * - er td;omega
  clear * - ii vn iv en eu er rn ki so bn td nd sh wi zero z3 zl g0 par
  have wk:-k<=w+i:=by omega
  have key:0<=64*k+27*w+37*i-64*e-128*v:=by
   clear * - ii vn iv en eu ki so bn nd zero z3 par wk
   by_cases hi:i=1
   ·have ee:=nd (.inl hi)
    by_cases h1:k= -1 <;> omega
   by_cases hv:v=1
   ·have ee:=nd (.inr hv)
    specialize z3 hv
    by_cases h2:k<=2 <;> omega
   by_cases h2:k<=1
   ·by_cases h0:k=0 <;> omega
   omega
  rcases zl with zl|zl
  ·by_cases hv:v=1
   ·omega
   by_cases hr:r=1
   ·omega
   omega
  ·clear * - key zl ii g0;omega
 have gp:0<g:=by omega
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aJ:0<=i:=by omega
  have aH:0<=v:=by clear * - vn;omega
  have aA:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aD:0<=1+(-e):=by clear * - eu;omega
  have aI:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aB:0<=r:=by clear * - rn;omega
  have aG:0<=i+k:=by clear * - ki;omega
  have aF:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aw:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have aC:0<=(-16)*((g-(2:ℤ)^l*D)/16)+i+r:=by clear * - lg gd ds;omega
  have al:(0<=(-v)\/0<=(-2)+r):=by clear * - vr iv ii vn;omega
  have am:0<=(-1)+(1737216)*((g-(2:ℤ)^l*D)/16)+(217152)*e+(-280000)*i+(-108576)*k+(-108576)*r+(434304)*v+(16965)*w:=by clear * - bad gd ds;omega
  have ab:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ao:(0<=k+(-r)\/0<=(-1)+(-k)+r):=by omega
  have ai:(0<=(-((g-(2:ℤ)^l*D)/16))\/0<=(-1)+((g-(2:ℤ)^l*D)/16)):=by clear * - ii gd ds;omega
  have av:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  have ak:(0<=(-i)\/0<=(-1)+i):=by omega
  have ap:(0<=(-v)\/0<=(-1)+v):=by omega
  have a8:(0<=(-4)+(2)*k+(-r)+(2)*w\/0<=3+(-2)*k+r+(-2)*w):=by omega
  have aq:(0<=6+(-k)\/0<=(-7)+k):=by omega
  have a9:(0<=7+(-((r-e)/2))\/0<=(-8)+((r-e)/2)):=by omega
  have aj:(0<=1+(-((g-(2:ℤ)^l*D)/16))\/0<=(-2)+((g-(2:ℤ)^l*D)/16)):=by clear * - ii gd ds;omega
  exact G75L7z12.cert (.branch 4 (.branch 2 (.branch 1 (.leaf ((g-(2:ℤ)^l*D)/16)) (.leaf e)) (.branch 3 (.leaf ((r-e)/2)) (.leaf i))) (.branch 6 (.branch 5 (.leaf k) (.leaf r)) (.branch 7 (.leaf v) (.leaf w)))) ⟨⟨⟨⟨aJ,aH⟩,⟨aA,⟨aD,aI⟩⟩⟩,⟨⟨aB,⟨aG,aF⟩⟩,⟨aw,⟨aC,al⟩⟩⟩⟩,⟨⟨⟨am,ab⟩,⟨ao,⟨ai,av⟩⟩⟩,⟨⟨ak,⟨ap,a8⟩⟩,⟨aq,⟨a9,aj⟩⟩⟩⟩⟩
 ·by_contra! bad
  have aJ:0<=i:=by omega
  have aH:0<=v:=by clear * - vn;omega
  have aA:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aD:0<=1+(-e):=by clear * - eu;omega
  have aI:(0<=(3*r-2*g)+(-e)+(-2)*((3*r-2*g-e)/2)/\0<=(-(3*r-2*g))+e+(2)*((3*r-2*g-e)/2)):=by clear * - er gd;omega
  have aB:0<=(2)*(3*k-2*g)+(-(3*w-4*g))+(9)*i+(-12)*v:=by clear * - so bn;omega
  have aG:0<=a:=by clear * - an;omega
  have aF:0<=(8*((2:ℤ)^l*D)+g):=by clear * - lo upp;omega
  have aw:(0<=(3*k-2*g)+(-(3*r-2*g))+(3*w-4*g)+(-16)*((3*(k-r+w)-4*g)/16)/\0<=(-(3*k-2*g))+(3*r-2*g)+(-(3*w-4*g))+(16)*((3*(k-r+w)-4*g)/16)):=by clear * - td gd;omega
  have aC:(0<=(3*k-2*g)+(-(3*r-2*g))+(-3)*(k-r)/\0<=(-(3*k-2*g))+(3*r-2*g)+(3)*(k-r)):=by clear * - gd;omega
  have al:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have am:(0<=(3*r-2*g)+(3*w-4*g)+(-3)*a/\0<=(-(3*r-2*g))+(-(3*w-4*g))+(3)*a):=by clear * - wm;omega
  have ab:0<=(2)*(3*r-2*g)+(-(3*w-4*g))+(3)*i+(-12)*v:=by clear * - wv;omega
  have ao:0<=6+(4)*(3*r-2*g)+(-5)*(3*w-4*g)+(-6)*e+(15)*i:=by clear * - wp;omega
  have ai:0<=(-3)+(-40716)*(8*((2:ℤ)^l*D)+g)+(-108576)*(3*k-2*g)+(-108576)*(3*r-2*g)+(16965)*(3*w-4*g)+(651456)*e+(-840000)*i+(1302912)*v:=by clear * - bad;omega
  have av:(0<=(-e)\/0<=(-1)+e):=by omega
  have ak:(0<=(-1)+(-((3*r-2*g-e)/2))\/0<=((3*r-2*g-e)/2)):=by omega
  have ap:(0<=(-1)+(-((3*(k-r+w)-4*g)/16))\/0<=((3*(k-r+w)-4*g)/16)):=by omega
  have a8:(0<=(-1)+(-(k-r))\/0<=(k-r)):=by omega
  have aq:(0<=(-((3*(k-r+w)-4*g)/16))\/0<=(-1)+((3*(k-r+w)-4*g)/16)):=by omega
  have a9:(0<=(-i)\/0<=(-1)+i):=by omega
  have aj:(0<=(-4)+(-(k-r))\/0<=3+(k-r)):=by omega
  have aS:(0<=(-4)+(-(3*k-2*g))\/0<=3+(3*k-2*g)):=by omega
  have a_:(0<=(-2)+(-((3*(k-r+w)-4*g)/16))\/0<=1+((3*(k-r+w)-4*g)/16)):=by omega
  have aL:(0<=(-v)\/0<=(-1)+v):=by omega
  have aP:(0<=16+(-(3*r-2*g))\/0<=(-17)+(3*r-2*g)):=by omega
  have aW:(0<=(-a)\/0<=(-1)+a):=by omega
  have aU:(0<=(-3)+(-((3*(k-r+w)-4*g)/16))\/0<=2+((3*(k-r+w)-4*g)/16)):=by omega
  have aN:(0<=(-16)+(-(3*w-4*g))\/0<=15+(3*w-4*g)):=by omega
  have aQ:(0<=2+(-(3*k-2*g))\/0<=(-3)+(3*k-2*g)):=by omega
  have aM:(0<=8+(-(3*r-2*g))\/0<=(-9)+(3*r-2*g)):=by omega
  have aV:(0<=(-3)+(-(k-r))\/0<=2+(k-r)):=by omega
  have aR:(0<=1+(-a)\/0<=(-2)+a):=by omega
  have aX:(0<=4+(-((3*r-2*g-e)/2))\/0<=(-5)+((3*r-2*g-e)/2)):=by omega
  have aZ:(0<=1+(-(3*k-2*g))\/0<=(-2)+(3*k-2*g)):=by omega
  have aY:(0<=(-(k-r))\/0<=(-1)+(k-r)):=by omega
  have aK:(0<=1+(-((3*r-2*g-e)/2))\/0<=(-2)+((3*r-2*g-e)/2)):=by omega
  have aO:(0<=1+(-(k-r))\/0<=(-2)+(k-r)):=by omega
  have aT:(0<=2+(-((3*r-2*g-e)/2))\/0<=(-3)+((3*r-2*g-e)/2)):=by omega
  have b7:(0<=2+(-a)\/0<=(-3)+a):=by omega
  exact G75L7z13.cert (.branch 5 (.branch 2 (.branch 1 (.leaf (8*((2:ℤ)^l*D)+g)) (.leaf (3*k-2*g))) (.branch 3 (.leaf (3*r-2*g)) (.branch 4 (.leaf (3*w-4*g)) (.leaf a)))) (.branch 8 (.branch 6 (.leaf e) (.branch 7 (.leaf i) (.leaf (k-r)))) (.branch 9 (.leaf ((3*(k-r+w)-4*g)/16)) (.branch 10 (.leaf v) (.leaf ((3*r-2*g-e)/2)))))) ⟨⟨⟨⟨⟨aJ,aH⟩,⟨aA,⟨aD,aI⟩⟩⟩,⟨⟨aB,aG⟩,⟨aF,⟨aw,aC⟩⟩⟩⟩,⟨⟨⟨al,am⟩,⟨ab,⟨ao,ai⟩⟩⟩,⟨⟨av,ak⟩,⟨ap,⟨a8,aq⟩⟩⟩⟩⟩,⟨⟨⟨⟨a9,aj⟩,⟨aS,⟨a_,aL⟩⟩⟩,⟨⟨aP,aW⟩,⟨aU,⟨aN,aQ⟩⟩⟩⟩,⟨⟨⟨aM,aV⟩,⟨aR,⟨aX,aZ⟩⟩⟩,⟨⟨aY,aK⟩,⟨aO,⟨aT,b7⟩⟩⟩⟩⟩⟩
def long75_8_0:ueU:=⟨424246,642863,-318178,-12989,-642854,1000003,-999997,642854,0⟩
theorem kzM {j l:ℕ} (lj:l+3<=j) (hl:l=1):long75_8_0.Good75 72875 437233 j l:=by
 refine ⟨by decide,by decide,by decide,by decide,?_⟩
 intro i b v k r e w g a z u n D ft node sharp cash pos floor T t0 special
 obtain ⟨hp,lo,gg,dd,tt,stp,ng⟩:=a7 ft lj
 have pd:2∣(2:ℤ)^l:=show (2:ℤ)^1∣2^l from pow_dvd_pow _ (by omega)
 have gd:16∣g:=(mul_dvd_mul_left 8 pd).trans gg
 have td:=pd.trans tt
 have ds:=pd.trans dd
 have upp:0<g->8*(2:ℤ)^l<=g:=fun gp=>Int.le_of_dvd gp gg
 have mov (hn:(2:ℤ)^l*D<0):=(ng hn).1
 have lh:(2:ℤ)^l=2:=by rw[hl];decide
 have cs:=ft.cases
 have an:=ft.an
 obtain ⟨ii,bi,bn,vn,iv,en,eu,er,rn,ki,so⟩:=ft.st
 clear ft ng dd gg pd
 simp only [ueU.value,long75_8_0,zero_mul,add_zero]
 simp only [cond_true] at cs
 rcases cs with ⟨g0,wi,zero,z3,zl⟩|⟨ge,zz,ve,ht⟩
 ·have nd:=node g0
  have sh:=sharp g0
  have sp:=special g0
  try simp only [g0,lt_self_iff_false,if_false]
  by_contra! bad
  have aO:(0<=(-2)+((2:ℤ)^l)/\0<=2+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aM:0<=i:=by omega
  have aG:0<=v:=by clear * - vn;omega
  have aJ:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aN:0<=e:=by clear * - en;omega
  have aH:0<=1+(-e):=by clear * - eu;omega
  have aL:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aK:0<=r:=by clear * - rn;omega
  have aF:0<=i+k:=by clear * - ki;omega
  have aI:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aq:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have av:(0<=((2:ℤ)^l*D)\/(0<=(-3)*((2:ℤ)^l)+(-k)+r+(-w)\/(0<=(-3)*((2:ℤ)^l)+k+(-r)+w\/((0<=(-((2:ℤ)^l))+k+(-r)+w/\0<=((2:ℤ)^l)+(-k)+r+(-w))\/(0<=((2:ℤ)^l)+k+(-r)+w/\0<=(-((2:ℤ)^l))+(-k)+r+(-w)))))):=by clear * - mov;omega
  have aj:0<=cash:=by clear * - pos;omega
  have aw:(0<=g/\0<=(-g)):=by clear * - g0;omega
  have ak:0<=i+r+(-w):=by clear * - wi;omega
  have aD:(0<=w\/0<=k+w):=by clear * - zero;omega
  have ao:(0<=(-v)\/0<=(-2)+r):=by clear * - z3 iv ii vn;omega
  have aA:(0<=(-v)\/(0<=w\/0<=(-1)+k+w)):=by clear * - z3 iv ii vn;omega
  have a9:(0<=(-i)+(-v)\/0<=(-e)):=by clear * - nd ii vn iv;omega
  have aB:(0<=(-r)\/(0<=(-2)+r\/(0<=(-w)\/(0<=(-2)+w\/0<=1+(-k))))):=by clear * - sh;omega
  have ai:0<=T:=by clear * - t0;omega
  have am:(0<=(-1)+r\/(0<=(-1)+(-w)\/(0<=(-1)+w\/(0<=(-1)+i\/(0<=(-1)+v\/(0<=(-3)+k\/(0<=1+(-k)\/0<=(-6)+(64)*T+cash))))))):=by clear * - sp rn ii vn;omega
  have al:0<=(-1)+(-437233)*T+(-72875)*cash+(-642854)*((2:ℤ)^l*D)+(318178)*e+(642854)*g+(-1000003)*i+(-424246)*k+(-642863)*r+(999997)*v+(12989)*w:=by clear * - bad g0;omega
  have aC:(0<=(-e)\/0<=(-1)+e):=by omega
  have a8:(0<=(-T)\/0<=(-1)+T):=by omega
  have ab:(0<=(-i)\/0<=(-1)+i):=by omega
  have ap:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  have aP:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  exact G75L8z00.cert (.branch 6 (.branch 3 (.branch 1 (.leaf T) (.branch 2 (.leaf cash) (.leaf ((2:ℤ)^l*D)))) (.branch 4 (.leaf e) (.branch 5 (.leaf ((2:ℤ)^l)) (.leaf g)))) (.branch 9 (.branch 7 (.leaf ((r-e)/2)) (.branch 8 (.leaf i) (.leaf k))) (.branch 10 (.leaf r) (.branch 11 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aO,⟨aM,aG⟩⟩,⟨⟨aJ,aN⟩,⟨aH,aL⟩⟩⟩,⟨⟨aK,⟨aF,aI⟩⟩,⟨⟨aq,av⟩,⟨aj,aw⟩⟩⟩⟩,⟨⟨⟨ak,⟨aD,ao⟩⟩,⟨⟨aA,a9⟩,⟨aB,ai⟩⟩⟩,⟨⟨am,⟨al,aC⟩⟩,⟨⟨a8,ab⟩,⟨ap,aP⟩⟩⟩⟩⟩
 have gp:0<g:=by omega
 clear special
 specialize upp gp
 try simp only [if_pos gp]
 rcases ht with ⟨gr,far,fd,wf,wc⟩|⟨kn,lg,vr,un,np,nv0⟩|⟨wm,wv,wp,va⟩
 ·omega
 ·by_contra! bad
  have aO:0<=i:=by omega
  have aM:0<=v:=by clear * - vn;omega
  have aG:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aJ:0<=1+(-e):=by clear * - eu;omega
  have aN:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aH:0<=r:=by clear * - rn;omega
  have aL:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aK:0<=cash:=by clear * - pos;omega
  have aF:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aI:(0<=k+(-r)+w/\0<=(-k)+r+(-w)):=by clear * - kn;omega
  have aq:0<=(-2)*((g-(2:ℤ)^l*D)/2)+i+r:=by clear * - lg gd ds;omega
  have av:0<=T:=by clear * - t0;omega
  have aj:0<=(-1)+(-437233)*T+(-72875)*cash+(1285708)*((g-(2:ℤ)^l*D)/2)+(318178)*e+(-1000003)*i+(-424246)*k+(-642863)*r+(999997)*v+(12989)*w:=by clear * - bad gd ds;omega
  have aw:(0<=(-i)\/0<=(-1)+i):=by omega
  have ak:(0<=(-e)\/0<=(-1)+e):=by omega
  have aD:(0<=(-1)+(-((r-e)/2))\/0<=((r-e)/2)):=by omega
  have ao:(0<=1+(-2)*r+(3)*w\/0<=(-2)+(2)*r+(-3)*w):=by omega
  have aA:(0<=(-k)\/0<=(-1)+k):=by omega
  have a9:(0<=(-v)\/0<=(-1)+v):=by omega
  have aB:(0<=(-1)+k+(-r)\/0<=(-k)+r):=by omega
  have ai:(0<=(-((g-(2:ℤ)^l*D)/2))\/0<=(-1)+((g-(2:ℤ)^l*D)/2)):=by clear * - ii gd ds;omega
  have am:(0<=(-((r-e)/2))\/0<=(-1)+((r-e)/2)):=by omega
  have al:(0<=1+(-((g-(2:ℤ)^l*D)/2))\/0<=(-2)+((g-(2:ℤ)^l*D)/2)):=by clear * - ii gd ds;omega
  have aC:(0<=1+(-((r-e)/2))\/0<=(-2)+((r-e)/2)):=by omega
  have a8:(0<=2+(-((g-(2:ℤ)^l*D)/2))\/0<=(-3)+((g-(2:ℤ)^l*D)/2)):=by clear * - ii gd ds;omega
  have ab:(0<=(-2)+(-2)*r+(3)*w\/0<=1+(2)*r+(-3)*w):=by omega
  have ap:(0<=1+k+(-r)\/0<=(-2)+(-k)+r):=by omega
  exact G75L8z02.cert (.branch 5 (.branch 2 (.branch 1 (.leaf T) (.leaf cash)) (.branch 3 (.leaf ((g-(2:ℤ)^l*D)/2)) (.branch 4 (.leaf e) (.leaf ((r-e)/2))))) (.branch 7 (.branch 6 (.leaf i) (.leaf k)) (.branch 8 (.leaf r) (.branch 9 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨aO,⟨aM,aG⟩⟩,⟨aJ,⟨aN,aH⟩⟩⟩,⟨⟨aL,⟨aK,aF⟩⟩,⟨⟨aI,aq⟩,⟨av,aj⟩⟩⟩⟩,⟨⟨⟨aw,⟨ak,aD⟩⟩,⟨⟨ao,aA⟩,⟨a9,aB⟩⟩⟩,⟨⟨ai,⟨am,al⟩⟩,⟨⟨aC,a8⟩,⟨ab,ap⟩⟩⟩⟩⟩
 ·by_contra! bad
  have aO:(0<=(-2)+((2:ℤ)^l)/\0<=2+(-((2:ℤ)^l))):=by clear * - lh;omega
  have aM:0<=i:=by omega
  have aG:0<=v:=by clear * - vn;omega
  have aJ:0<=1+(-i)+(-v):=by clear * - iv;omega
  have aN:0<=e:=by clear * - en;omega
  have aH:0<=1+(-e):=by clear * - eu;omega
  have aL:(0<=(-e)+(-2)*((r-e)/2)+r/\0<=e+(2)*((r-e)/2)+(-r)):=by clear * - er;omega
  have aK:0<=(3)*i+(2)*k+(-4)*v+(-w):=by clear * - so bn;omega
  have aF:0<=a:=by clear * - an;omega
  have aI:0<=((2:ℤ)^l*D)+((2:ℤ)^l):=by clear * - lo;omega
  have aq:0<=cash:=by clear * - pos;omega
  have av:(0<=k+(-2)*((k-r+w)/2)+(-r)+w/\0<=(-k)+(2)*((k-r+w)/2)+r+(-w)):=by clear * - td;omega
  have aj:(0<=g+(-16)*(g/16)/\0<=(-g)+(16)*(g/16)):=by clear * - gd;omega
  have aw:0<=(-8)*((2:ℤ)^l)+g:=by clear * - upp;omega
  have ak:0<=e+(-v):=by clear * - ve en iv ii vn;omega
  have aD:(0<=(-a)+(-2)*g+r+w/\0<=a+(2)*g+(-r)+(-w)):=by clear * - wm;omega
  have ao:0<=i+(2)*r+(-4)*v+(-w):=by clear * - wv;omega
  have aA:0<=2+(-2)*e+(4)*g+(5)*i+(4)*r+(-5)*w:=by clear * - wp;omega
  have a9:0<=T:=by clear * - t0;omega
  have aB:0<=(-1)+(-437233)*T+(-72875)*cash+(-642854)*((2:ℤ)^l*D)+(318178)*e+(642854)*g+(-1000003)*i+(-424246)*k+(-642863)*r+(999997)*v+(12989)*w:=by clear * - bad;omega
  have ai:(0<=9+(-k)\/0<=(-10)+k):=by omega
  have am:(0<=(-e)\/0<=(-1)+e):=by omega
  have al:(0<=(-i)\/0<=(-1)+i):=by omega
  have aC:(0<=11+(-r)\/0<=(-12)+r):=by omega
  have a8:(0<=9+(-((k-r+w)/2))\/0<=(-10)+((k-r+w)/2)):=by omega
  have ab:(0<=10+(-r)\/0<=(-11)+r):=by omega
  have ap:(0<=19+(-w)\/0<=(-20)+w):=by omega
  have aP:(0<=5+(-((r-e)/2))\/0<=(-6)+((r-e)/2)):=by omega
  have aR:(0<=10+(-((k-r+w)/2))\/0<=(-11)+((k-r+w)/2)):=by omega
  have aS:(0<=(-v)\/0<=(-1)+v):=by omega
  have aQ:(0<=(-a)\/0<=(-1)+a):=by omega
  have aU:(0<=21+(-w)\/0<=(-22)+w):=by omega
  have aT:(0<=16+(-g)\/0<=(-17)+g):=by omega
  have aV:(0<=1+(-(g/16))\/0<=(-2)+(g/16)):=by omega
  exact G75L8z03.cert (.branch 7 (.branch 3 (.branch 1 (.leaf T) (.branch 2 (.leaf a) (.leaf cash))) (.branch 5 (.branch 4 (.leaf ((2:ℤ)^l*D)) (.leaf e)) (.branch 6 (.leaf ((2:ℤ)^l)) (.leaf g)))) (.branch 11 (.branch 9 (.branch 8 (.leaf ((r-e)/2)) (.leaf i)) (.branch 10 (.leaf k) (.leaf (g/16)))) (.branch 13 (.branch 12 (.leaf ((k-r+w)/2)) (.leaf r)) (.branch 14 (.leaf v) (.leaf w))))) ⟨⟨⟨⟨⟨aO,aM⟩,⟨aG,aJ⟩⟩,⟨⟨aN,aH⟩,⟨aL,aK⟩⟩⟩,⟨⟨⟨aF,aI⟩,⟨aq,av⟩⟩,⟨⟨aj,aw⟩,⟨ak,⟨aD,ao⟩⟩⟩⟩⟩,⟨⟨⟨⟨aA,a9⟩,⟨aB,ai⟩⟩,⟨⟨am,al⟩,⟨aC,a8⟩⟩⟩,⟨⟨⟨ab,ap⟩,⟨aP,aR⟩⟩,⟨⟨aS,aQ⟩,⟨aU,⟨aT,aV⟩⟩⟩⟩⟩⟩
end ProximityPrize.SubmissionBinaryLower.T60
